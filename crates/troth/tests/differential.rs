//! The interpreter against the Lean semantics, on random programs. `trothck` runs the lowered program, which has the
//! outcomes that `Troth/Source.lean` defines (`source_run`), so this tests that definition and the tree.

use troth::checker::{self, Checker};
use troth::interp::{self, Fault, Outcome, Value, core_text};
use troth::types::{Fn, Program};

const FUEL: u64 = 20_000;

#[derive(Default, Debug)]
struct Counts {
    done: usize,
    /// Calls with `&mut` arguments that returned inside of these.
    borrows: usize,
    /// Those of them with an element of an array.
    elements: usize,
    /// Those of them with an element of an array of structs, or a part of one.
    rows: usize,
    /// Two elements were the same.
    same: usize,
    faults: usize,
    /// Runs that returned, in programs that read, and that store, elements of arrays of structs.
    row_reads: usize,
    row_stores: usize,
    /// The same for programs with a `permutation` of these.
    row_perms: usize,
    /// Lean refused to create an array, because it is too large.
    limits: usize,
    /// At least one side ran out of fuel.
    inconclusive: usize,
    contracts: usize,
    /// Programs that don't compile because of a limit.
    too_large: usize,
}

/// Compares one run. `Err` describes a difference.
fn compare(
    (p, src): (&Program, &str),
    f: &Fn,
    ours: &interp::Run,
    lean: &checker::Run,
    n: &mut Counts,
) -> Result<(), String> {
    let same = |spec: Result<bool, _>, lean: bool, n: &mut Counts| match spec {
        Ok(ours) if ours != lean => Err(format!("contract: {ours} here, {lean} in Lean")),
        Ok(_) => {
            n.contracts += 1;
            Ok(())
        }
        Err(_) => Ok(()),
    };
    if lean.outcome == checker::Outcome::Limit {
        // Lean compares the length with the limit before it evaluates the element, which may fault.
        // It doesn't say whether the contracts hold.
        n.limits += 1;
        return match &ours.outcome {
            Outcome::Limit | Outcome::Fault(..) | Outcome::Fuel => Ok(()),
            other => Err(format!("{other:?} here, a limit in Lean")),
        };
    }
    same(ours.requires, lean.req, n)?;
    match (&ours.outcome, &lean.outcome) {
        (Outcome::Done(v, finals), checker::Outcome::Done(text, ens)) => {
            let finals = finals.iter().zip(&f.vars[f.vals..]).map(|(v, x)| (v, &x.ty));
            let ours_text = core_text(p, [(v, &f.ret)].into_iter().chain(finals));
            if ours_text != *text {
                return Err(format!("result: {ours_text} here, {text} in Lean"));
            }
            n.done += 1;
            n.borrows += ours.borrows;
            n.elements += ours.elements;
            n.rows += ours.rows;
            same(ours.ensures.expect("it returned"), *ens, n)
        }
        (Outcome::Fault(fault, span), checker::Outcome::Fault(name)) if fault.to_string() == *name => {
            n.faults += 1;
            n.same += (*fault == Fault::Assert && !src[span.start..].starts_with("assert")) as usize;
            Ok(())
        }
        (Outcome::Fuel, _) | (_, checker::Outcome::Fuel) => {
            n.inconclusive += 1;
            Ok(())
        }
        (a, b) => Err(format!("{a:?} here, {b:?} in Lean")),
    }
}

fn check_seed(lean: &Checker, seed: u64, n: &mut Counts) {
    let (src, calls) = troth::r#gen::generate(seed);
    let compiled = match troth::compile(&src) {
        // Several calls, enums or large structs inside each other can be too much.
        Err(d) if ["spec-too-large", "type-too-large", "list-too-long"].contains(&d[0].code) => {
            return n.too_large += 1;
        }
        compiled => compiled.unwrap_or_else(|d| panic!("seed {seed}: {d:?}\n{src}")),
    };
    assert_eq!(lean.well_typed(&compiled.tree), Ok(true), "seed {seed}\n{src}");
    let index = |name: &str| compiled.program.fns.iter().position(|f| f.name == name).unwrap();
    let calls: Vec<(usize, Vec<Value>)> = calls.into_iter().map(|(f, args)| (index(&f), args)).collect();
    let p = &compiled.program;
    let text = |f: usize, args: &[Value]| core_text(p, args.iter().zip(p.fns[f].vars.iter().map(|v| &v.ty)));
    let texts: Vec<_> = calls.iter().map(|(f, args)| (*f, text(*f, args))).collect();
    let runs = lean.run(&compiled.tree, &texts, FUEL).unwrap_or_else(|e| panic!("seed {seed}: {e}"));
    let (tree, done) = (troth_core::source::program(&compiled.tree), n.done);
    for ((f, args), run) in calls.into_iter().zip(runs) {
        let run = run.expect("the arguments have the right types");
        let ours = interp::run(p, f, args.clone(), FUEL, false);
        if let Err(difference) = compare((p, &src), &p.fns[f], &ours, &run, n) {
            panic!("seed {seed}, f{f}({args:?})\n{difference}\n{src}");
        }
    }
    n.row_reads += if tree.contains("(row (pair") { n.done - done } else { 0 };
    n.row_stores += if tree.contains("(storerow") { n.done - done } else { 0 };
    let perms = tree.contains("(perm ") && tree.contains("(rows ");
    // Only core shows what is compared.
    if perms && lean.core(&compiled.tree).unwrap().contains("(perm (cols") {
        n.row_perms += n.done - done;
    }
}

#[test]
fn interpreter_agrees_with_lean() {
    let lean = Checker::find().unwrap();
    let programs: u64 = std::env::var("PROGRAMS").map_or(1500, |n| n.parse().unwrap());
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get()) as u64;
    let counts: Vec<Counts> = std::thread::scope(|s| {
        let lean = &lean;
        let work = |t: u64| {
            move || {
                let mut n = Counts::default();
                (t..programs).step_by(threads as usize).for_each(|seed| check_seed(lean, seed, &mut n));
                n
            }
        };
        let running: Vec<_> = (0..threads).map(|t| s.spawn(work(t))).collect();
        running.into_iter().map(|r| r.join().unwrap()).collect()
    });
    let sum = |field: fn(&Counts) -> usize| counts.iter().map(field).sum::<usize>();
    let (done, faults) = (sum(|n| n.done), sum(|n| n.faults));
    let (inconclusive, contracts) = (sum(|n| n.inconclusive), sum(|n| n.contracts));
    let limits = sum(|n| n.limits);
    let (borrows, elements, same) = (sum(|n| n.borrows), sum(|n| n.elements), sum(|n| n.same));
    let rows = sum(|n| n.rows);
    println!(
        "{done} returned, with {borrows} calls with `&mut` arguments inside, {faults} faulted, {limits} too large, {inconclusive} inconclusive"
    );
    let too_large = sum(|n| n.too_large);
    println!(
        "{elements} of these calls had an element there, {rows} one of an array of structs, and {same} faults come from the same \
         one twice"
    );
    let (row_reads, row_stores) = (sum(|n| n.row_reads), sum(|n| n.row_stores));
    let row_perms = sum(|n| n.row_perms);
    println!(
        "{row_reads} returned in programs that read structs in arrays, {row_stores} where they store them, {row_perms} with a permutation of them"
    );
    println!("{contracts} contracts, {too_large} programs too large");
    // Otherwise the generator has stopped testing anything.
    assert!(done > 1000 && faults > 1000 && limits > 10 && inconclusive < (done + faults) / 10);
    assert!(borrows > 300 && elements > 80 && rows > 20 && same > 15);
    assert!(row_reads > 500 && row_stores > 300 && row_perms > 100);
    assert!((too_large as u64) < programs / 100);
}
