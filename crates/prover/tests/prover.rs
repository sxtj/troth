use troth_core::sexpr::{Sexpr, parse};
use troth_core::*;
use troth_prover::{Limits, Outcome, Reason, check, prove};

fn ob(hyps: &str, goal: &str) -> Ob {
    Ob::read(&parse(&format!("(ob 0 0 test ({hyps}) {goal} ())")).unwrap()[0]).unwrap()
}

/// `a` is `(var 0)`, `target` 1, `lo` 2, `hi` 3.
const SEARCH: &str = "(hasty (var 0) (arr -9223372036854775808 9223372036854775807))
    (hasty (var 1) (int -9223372036854775808 9223372036854775807))
    (hasty (var 2) (int 0 18446744073709551615)) (hasty (var 3) (int 0 18446744073709551615))
    (all 0 (len (var 0)) (all (bvar 0) (len (var 0)) (le (sel (var 0) (bvar 1)) (sel (var 0) (bvar 0)))))
    (and (le (var 2) (var 3)) (and (le (var 3) (len (var 0)))
      (and (all 0 (var 2) (lt (sel (var 0) (bvar 0)) (var 1)))
        (all (var 3) (len (var 0)) (lt (var 1) (sel (var 0) (bvar 0)))))))";
const MID: &str = "(add (var 2) (div (sub (var 3) (var 2)) 2))";

fn valid() -> Vec<(&'static str, Ob)> {
    let search = |more: &str, goal: &str| {
        ob(&format!("{SEARCH} {more}").replace("MID", MID), &goal.replace("MID", MID))
    };
    let store =
        "(hasty (var 0) (arr 0 255)) (hasty (var 1) (int 0 255)) (le 0 (var 2)) (lt (var 2) (len (var 0)))";
    vec![
        ("transitivity", ob("(le (var 0) (var 1)) (le (var 1) (var 2))", "(le (var 0) (var 2))")),
        // The first side needs no bound of a factor. The other one does, and it has as many facts.
        (
            "a bound of a factor on the second side of a split",
            ob(
                "(perm (var 1) (var 0)) (eq (var 2) (add (var 3) (var 6))) (le (var 6) (var 7)) (le 0 (var 5))
                 (le 0 (var 2)) (imp (le (var 8) 0) (not (perm (var 0) (var 1))))
                 (imp (not (le (var 8) 0)) (le (add (var 3) (var 7)) 10))",
                "(le (mul (var 2) (var 5)) (mul 10 (var 5)))",
            ),
        ),
        (
            "a lower bound of a factor",
            ob(
                "(eq (var 0) (add (var 1) (var 2))) (le 1 (var 1)) (le 1 (var 2)) (le 0 (var 3))",
                "(le (mul 2 (var 3)) (mul (var 0) (var 3)))",
            ),
        ),
        ("strict", ob("(lt (var 0) (var 1)) (lt (var 1) (var 2))", "(le (add (var 0) 2) (var 2))")),
        ("parity", ob("", "(not (eq (mul 2 (var 0)) (add (mul 2 (var 1)) 1)))")),
        (
            "parity of a system",
            ob(
                "(eq (add (var 0) (var 1)) (mul 2 (var 2))) (eq (sub (var 0) (var 1)) (add (mul 2 (var 3)) 1))",
                "false",
            ),
        ),
        ("rounding", ob("(lt 0 (mul 3 (var 0)))", "(le 3 (mul 3 (var 0)))")),
        (
            "mid does not overflow",
            search("(lt (var 2) (var 3))", "(and (le 0 MID) (le MID 18446744073709551615))"),
        ),
        (
            "hi - lo does not overflow",
            search(
                "(lt (var 2) (var 3))",
                "(and (le 0 (sub (var 3) (var 2))) (le (sub (var 3) (var 2)) 18446744073709551615))",
            ),
        ),
        ("mid in bounds", search("(lt (var 2) (var 3))", "(and (le 0 MID) (lt MID (len (var 0))))")),
        (
            "found",
            search(
                "(lt (var 2) (var 3)) (eq (sel (var 0) MID) (var 1))",
                "(and (le MID (len (var 0))) (imp (lt MID (len (var 0))) (eq (sel (var 0) MID) (var 1))))",
            ),
        ),
        (
            "found, not at the end",
            search(
                "(lt (var 2) (var 3)) (eq (sel (var 0) MID) (var 1))",
                "(imp (eq MID (len (var 0))) (all 0 (len (var 0)) (not (eq (sel (var 0) (bvar 0)) (var 1)))))",
            ),
        ),
        (
            "not found",
            search(
                "(not (lt (var 2) (var 3)))",
                "(all 0 (len (var 0)) (not (eq (sel (var 0) (bvar 0)) (var 1))))",
            ),
        ),
        (
            "lo step, below",
            search(
                "(lt (var 2) (var 3)) (not (eq (sel (var 0) MID) (var 1))) (lt (sel (var 0) MID) (var 1))",
                "(all 0 (add MID 1) (lt (sel (var 0) (bvar 0)) (var 1)))",
            ),
        ),
        (
            "lo step, bounds",
            search(
                "(lt (var 2) (var 3)) (lt (sel (var 0) MID) (var 1))",
                "(and (le (add MID 1) (var 3)) (le (var 3) (len (var 0))))",
            ),
        ),
        (
            "hi step, above",
            search(
                "(lt (var 2) (var 3)) (not (eq (sel (var 0) MID) (var 1))) (not (lt (sel (var 0) MID) (var 1)))",
                "(all MID (len (var 0)) (lt (var 1) (sel (var 0) (bvar 0))))",
            ),
        ),
        ("hi step, bounds", search("(lt (var 2) (var 3))", "(and (le (var 2) MID) (le MID (len (var 0))))")),
        (
            "entry",
            ob(
                "(hasty (var 0) (arr 0 9))",
                "(and (le 0 (len (var 0))) (and (all 0 0 false) (all (len (var 0)) (len (var 0)) false)))",
            ),
        ),
        (
            "frame",
            ob(
                store,
                "(all 0 (len (var 0)) (imp (not (eq (bvar 0) (var 2))) (eq (sel (upd (var 0) (var 2) (var 1)) (bvar 0)) (sel (var 0) (bvar 0)))))",
            ),
        ),
        ("store", ob(store, "(eq (sel (upd (var 0) (var 2) (var 1)) (var 2)) (var 1))")),
        ("store keeps the length", ob(store, "(lt (var 2) (len (upd (var 0) (var 2) (var 1))))")),
        (
            "store extends an invariant",
            ob(
                &format!("{store} (all 0 (var 2) (lt (sel (var 0) (bvar 0)) 7)) (lt (var 1) 7)"),
                "(all 0 (add (var 2) 1) (lt (sel (upd (var 0) (var 2) (var 1)) (bvar 0)) 7))",
            ),
        ),
        (
            "swap",
            ob(
                "(hasty (var 0) (arr 0 9)) (le 0 (var 1)) (lt (var 1) (var 2)) (lt (var 2) (len (var 0)))",
                "(eq (sel (upd (upd (var 0) (var 1) (sel (var 0) (var 2))) (var 2) (sel (var 0) (var 1))) (var 1)) (sel (var 0) (var 2)))",
            ),
        ),
        (
            "element range",
            ob(store, "(and (le 0 (add (sel (var 0) (var 2)) 1)) (le (add (sel (var 0) (var 2)) 1) 256))"),
        ),
        (
            "element range after a store",
            ob(
                &format!("{store} (le 0 (var 3)) (lt (var 3) (len (var 0)))"),
                "(le (sel (upd (var 0) (var 2) (var 1)) (var 3)) 255)",
            ),
        ),
        ("boolean", ob("(hasty (var 0) (int 0 1)) (not (eq (var 0) 0))", "(eq (var 0) 1)")),
        (
            "implication",
            ob("(imp (lt (var 0) 5) (lt (var 1) 5)) (lt (var 0) 3)", "(imp (lt 9 (var 2)) (lt (var 1) 7))"),
        ),
        (
            "nested disjunctions",
            ob(
                "(or (eq (var 0) 1) (or (eq (var 0) 2) (and (eq (var 0) 3) (lt (var 1) 0)))) (or (lt 0 (var 1)) (eq (var 1) 0))",
                "(or (eq (var 0) 2) (eq (mul (var 0) (var 0)) (mul (var 0) (var 0))))",
            ),
        ),
        (
            "pigeonhole",
            ob(
                "(or (eq (var 0) 1) (eq (var 0) 2)) (or (eq (var 1) 1) (eq (var 1) 2)) (or (eq (var 2) 1) (eq (var 2) 2))",
                "(or (eq (var 0) (var 1)) (or (eq (var 1) (var 2)) (eq (var 0) (var 2))))",
            ),
        ),
        ("aeq by reflexivity", ob("", "(aeq (upd (var 0) 1 2) (upd (var 0) 1 2))")),
        (
            "aeq by assumption",
            ob("(imp (lt 0 (var 2)) (aeq (var 0) (var 1))) (eq (var 2) 4)", "(aeq (var 0) (var 1))"),
        ),
        (
            "aeq gives elements",
            ob("(aeq (var 0) (upd (var 1) 2 5)) (lt 2 (len (var 1)))", "(eq (sel (var 0) 2) 5)"),
        ),
        ("aeq gives the length", ob("(aeq (var 0) (var 1))", "(eq (len (var 0)) (len (var 1)))")),
        (
            "congruence",
            ob("(eq (add (var 1) 1) (var 2))", "(eq (sel (var 0) (sub (var 2) 1)) (sel (var 0) (var 1)))"),
        ),
        (
            "quantifier with an offset",
            ob(
                "(all 1 (len (var 0)) (le (sel (var 0) (sub (bvar 0) 1)) (sel (var 0) (bvar 0)))) (lt 5 (len (var 0)))",
                "(le (sel (var 0) 2) (sel (var 0) 4))",
            ),
        ),
        (
            "quantifier without an array",
            ob("(all 0 (var 0) (not (eq (bvar 0) (var 1)))) (le 0 (var 1))", "(le (var 0) (var 1))"),
        ),
        (
            "exists",
            ob(
                "(le 0 (var 1)) (lt (var 1) (var 0)) (eq (sel (var 2) (var 1)) 3)",
                "(not (all 0 (var 0) (not (eq (sel (var 2) (bvar 0)) 3))))",
            ),
        ),
        ("remainder", ob("(le 0 (var 0))", "(and (le 0 (mod (var 0) 10)) (le (mod (var 0) 10) 9))")),
        ("negative division", ob("(eq (var 0) -7)", "(and (eq (div (var 0) 2) -3) (eq (mod (var 0) 2) -1))")),
        ("equal quotients", ob("(eq (var 0) (var 1))", "(eq (div (var 0) 3) (div (var 1) 3))")),
        (
            "product",
            ob(
                "(hasty (var 0) (int 0 65535)) (hasty (var 1) (int 0 65535))",
                "(and (le 0 (mul (var 0) (var 1))) (le (mul (var 0) (var 1)) 4294967295))",
            ),
        ),
        ("row and column", ob(CELL, "(lt (add (mul (var 0) (var 3)) (var 2)) (mul (var 1) (var 3)))")),
        (
            "sum of a loop",
            ob(
                "(eq (var 0) (mul (var 1) (var 2))) (eq (var 3) (add (var 0) (var 2))) (eq (var 4) (add (var 1) 1))",
                "(eq (var 3) (mul (var 4) (var 2)))",
            ),
        ),
        (
            "sum of odd numbers",
            ob(
                "(eq (var 0) (mul (var 1) (var 1))) (eq (var 2) (add (var 1) 1))",
                "(eq (add (var 0) (add (mul 2 (var 1)) 1)) (mul (var 2) (var 2)))",
            ),
        ),
        (
            "difference of squares",
            ob(
                "",
                "(eq (mul (add (var 0) (var 1)) (sub (var 0) (var 1))) (sub (mul (var 0) (var 0)) (mul (var 1) (var 1))))",
            ),
        ),
        ("square", ob("", "(le 0 (mul (var 0) (var 0)))")),
        (
            "signed product",
            ob(SIGNED, "(and (le -10000 (mul (var 0) (var 1))) (le (mul (var 0) (var 1)) 10000))"),
        ),
        (
            "product of bounds",
            ob(
                "(le 0 (var 0)) (le (var 0) (var 2)) (le 0 (var 1)) (le (var 1) (var 3))",
                "(le (mul (var 0) (var 1)) (mul (var 2) (var 3)))",
            ),
        ),
        (
            "integer square root",
            ob(
                "(lt (var 1) (mul (add (var 0) 1) (add (var 0) 1))) (le 0 (var 0)) (le (mul (var 2) (var 2)) (var 1))",
                "(le (var 2) (var 0))",
            ),
        ),
        (
            "quotient",
            ob(
                "(le 0 (var 0)) (lt 0 (var 1))",
                "(and (le 0 (div (var 0) (var 1))) (le (div (var 0) (var 1)) (var 0)))",
            ),
        ),
        (
            "signed quotient",
            ob(
                "(hasty (var 0) (int -128 127)) (hasty (var 1) (int -128 127)) (not (eq (var 1) 0)) (not (eq (var 1) -1))",
                "(and (le -128 (div (var 0) (var 1))) (le (div (var 0) (var 1)) 127))",
            ),
        ),
        (
            "ring buffer",
            ob(
                "(le 0 (var 0)) (lt (var 0) (len (var 1)))",
                "(lt (mod (add (var 0) 1) (len (var 1))) (len (var 1)))",
            ),
        ),
        ("negative divisor", ob("(le 0 (var 0))", "(le (div (var 0) -2) 0)")),
        ("aeq is symmetric", ob("(aeq (var 0) (var 1))", "(aeq (var 1) (var 0))")),
        ("aeq is transitive", ob("(aeq (var 0) (var 1)) (aeq (var 1) (var 2))", "(aeq (var 0) (var 2))")),
        (
            "aeq from elements",
            ob(
                "(eq (len (var 0)) (len (var 1))) (all 0 (len (var 0)) (eq (sel (var 0) (bvar 0)) (sel (var 1) (bvar 0))))",
                "(aeq (var 0) (var 1))",
            ),
        ),
        (
            "swap and swap back",
            ob(
                &format!("{INSIDE} (aeq (var 1) {}) (aeq (var 4) {})", swap(0), swap(1)),
                "(aeq (var 4) (var 0))",
            ),
        ),
        ("store of the same value", ob("", "(aeq (upd (var 0) (var 2) (sel (var 0) (var 2))) (var 0))")),
        ("read outside", ob("(le (len (var 0)) (var 1))", "(eq (sel (var 0) (var 1)) 0)")),
        (
            "read anywhere",
            ob(
                "(hasty (var 0) (arr 0 9))",
                "(and (le 0 (sel (var 0) (var 1))) (le (sel (var 0) (var 1)) 9))",
            ),
        ),
        ("swap", ob(INSIDE, &format!("(perm {} (var 0))", swap(0)))),
        (
            "swap of a rearranged array",
            ob(&format!("{INSIDE} (perm (var 0) (var 1))"), &format!("(perm {} (var 1))", swap(0))),
        ),
        (
            "swap of an equal array",
            ob(&format!("{INSIDE} (aeq (var 1) (var 0))"), &format!("(perm (var 1) {})", swap(0))),
        ),
        (
            "swap of neighbours",
            ob(
                "(le 0 (var 2)) (lt (var 3) (len (var 0))) (eq (var 2) (sub (var 3) 1)) (perm (var 0) (var 1))",
                "(perm (upd (upd (var 0) (var 3) (sel (var 0) (var 2))) (sub (var 3) 1) (sel (var 0) (add (var 2) 1))) (var 1))",
            ),
        ),
        (
            "swap with a temporary variable",
            ob(
                &format!("{INSIDE} (perm (var 0) (var 1)) (eq (var 4) (sel (var 0) (var 2)))"),
                "(perm (upd (upd (var 0) (var 2) (sel (var 0) (var 3))) (var 3) (var 4)) (var 1))",
            ),
        ),
        (
            "swap and a write of the same value",
            ob(
                &format!("{INSIDE} (perm (var 0) (var 1)) (eq (var 4) (sel (var 0) (var 3)))"),
                &format!("(perm (upd {} (var 2) (var 4)) (var 1))", swap(0)),
            ),
        ),
        ("perm is reflexive", ob("", "(perm (var 0) (var 0))")),
        ("perm is symmetric", ob("(perm (var 0) (var 1))", "(perm (var 1) (var 0))")),
        (
            "perm is transitive",
            ob(
                "(perm (var 1) (var 0)) (aeq (var 1) (var 2)) (perm (var 3) (var 2))",
                "(perm (var 0) (var 3))",
            ),
        ),
        (
            "perm after a call",
            ob(
                &format!("{INSIDE} (perm (var 4) {}) (perm (var 0) (var 1))", swap(0)),
                "(perm (var 4) (var 1))",
            ),
        ),
        (
            "perm gives the length",
            ob("(perm (var 0) (var 1)) (lt (var 2) (len (var 0)))", "(lt (var 2) (len (var 1)))"),
        ),
        // Tables with the columns 0 and 1, and 5 and 6.
        ("swap of rows", ob(&format!("{INSIDE} {INSIDE_1}"), &format!("(perm {} (cols (var 0) (var 1)))", swap_rows()))),
        ("perm of tables is reflexive", ob("", "(perm (cols (var 0) (var 1)) (cols (var 0) (var 1)))")),
        (
            "swap of rows after a call",
            ob(
                &format!("{INSIDE} {INSIDE_1} (perm (cols (var 5) (var 6)) {})", swap_rows()),
                "(perm (cols (var 0) (var 1)) (cols (var 5) (var 6)))",
            ),
        ),
        (
            "perm of equal tables",
            ob("(aeq (var 0) (var 5)) (aeq (var 6) (var 1))", "(perm (cols (var 0) (var 1)) (cols (var 5) (var 6)))"),
        ),
        (
            "perm of tables with a write of the same value to one column",
            ob("", "(perm (cols (var 0) (upd (var 1) (var 2) (sel (var 1) (var 2)))) (cols (var 0) (var 1)))"),
        ),
        (
            "perm of tables gives the length of the first columns",
            ob("(perm (cols (var 0) (var 1)) (cols (var 5) (var 6)))", "(eq (len (var 0)) (len (var 5)))"),
        ),
        ("perm by positions", ob(&positions(""), "(perm (var 0) (var 1))")),
        ("perm by positions, the other way around", ob(&positions(""), "(perm (var 1) (var 0))")),
        (
            "perm of tables by positions",
            ob(
                &positions("(eq (sel (var 5) (bvar 0)) (sel (var 6) (sel (var 2) (bvar 0))))"),
                "(perm (cols (var 0) (var 5)) (cols (var 1) (var 6)))",
            ),
        ),
        (
            "perm by positions and a swap",
            ob(
                &format!("{} (le 0 (var 3)) (lt (var 3) (var 4)) (lt (var 4) (len (var 1)))", positions("")),
                "(perm (var 0) (upd (upd (var 1) (var 3) (sel (var 1) (var 4))) (var 4) (sel (var 1) (var 3))))",
            ),
        ),
        // The first fact about all elements suggests the wrong array.
        (
            "perm from equal elements",
            ob(
                "(eq (len (var 0)) (len (var 1))) (eq (len (var 0)) (len (var 2))) (perm (var 1) (var 2))
                    (all 1 (len (var 0)) (eq (sel (var 0) (bvar 0)) (sel (var 2) (bvar 0))))
                    (all 0 (len (var 0)) (imp (not (eq (bvar 0) (var 3))) (eq (sel (var 0) (bvar 0)) (sel (var 1) (bvar 0)))))
                    (eq (sel (var 0) (var 3)) (sel (var 1) (var 3)))",
                "(perm (var 0) (var 2))",
            ),
        ),
    ]
}

/// Row `k` of array 0 is row `p[k]` of array 1, where `p` is array 2. `also` is about the index `bvar 0`.
fn positions(also: &str) -> String {
    let also = if also.is_empty() { "true" } else { also };
    format!(
        "(eq (len (var 0)) (len (var 1)))
            (all 0 (len (var 0)) (and (and (le 0 (sel (var 2) (bvar 0))) (lt (sel (var 2) (bvar 0)) (len (var 1))))
                (and (eq (sel (var 0) (bvar 0)) (sel (var 1) (sel (var 2) (bvar 0)))) {also})))
            (all 0 (len (var 0)) (all 0 (bvar 0) (not (eq (sel (var 2) (bvar 0)) (sel (var 2) (bvar 1))))))"
    )
}

/// Row 0 of 1 and column 2 of 3.
const CELL: &str = "(le 0 (var 0)) (lt (var 0) (var 1)) (le 0 (var 2)) (lt (var 2) (var 3))";
const SIGNED: &str = "(hasty (var 0) (int -100 100)) (hasty (var 1) (int -100 100))";
/// 2 and 3 are positions in 0.
const INSIDE: &str = "(le 0 (var 2)) (lt (var 2) (len (var 0))) (le 0 (var 3)) (lt (var 3) (len (var 0)))";

const INSIDE_1: &str = "(lt (var 2) (len (var 1))) (lt (var 3) (len (var 1)))";

/// The table of 0 and 1 with rows 2 and 3 exchanged.
fn swap_rows() -> String {
    format!("(cols {} {})", swap(0), swap(1))
}

/// An array with elements 2 and 3 exchanged.
fn swap(a: Var) -> String {
    format!("(upd (upd (var {a}) (var 2) (sel (var {a}) (var 3))) (var 3) (sel (var {a}) (var 2)))")
}

/// Each is one step away from a valid one.
fn invalid() -> Vec<(&'static str, Ob)> {
    let search = |more: &str, goal: &str| {
        ob(&format!("{SEARCH} {more}").replace("MID", MID), &goal.replace("MID", MID))
    };
    let store =
        "(hasty (var 0) (arr 0 255)) (hasty (var 1) (int 0 255)) (le 0 (var 2)) (le (var 2) (len (var 0)))";
    vec![
        ("transitivity", ob("(le (var 0) (var 1)) (le (var 1) (var 2))", "(lt (var 0) (var 2))")),
        ("strict", ob("(lt (var 0) (var 1)) (lt (var 1) (var 2))", "(le (add (var 0) 3) (var 2))")),
        ("parity", ob("", "(not (eq (mul 2 (var 0)) (add (mul 2 (var 1)) 2)))")),
        (
            "parity of a system",
            ob(
                "(eq (add (var 0) (var 1)) (mul 2 (var 2))) (eq (sub (var 0) (var 1)) (mul 2 (var 3)))",
                "false",
            ),
        ),
        ("rounding", ob("(lt 0 (mul 3 (var 0)))", "(le 4 (mul 3 (var 0)))")),
        (
            "lo + hi overflows",
            search("(lt (var 2) (var 3))", "(le (add (var 2) (var 3)) 9223372036854775807)"),
        ),
        ("mid in bounds without lo < hi", search("", "(lt MID (len (var 0)))")),
        (
            "not found",
            search(
                "(not (lt (add (var 2) 1) (var 3)))",
                "(all 0 (len (var 0)) (not (eq (sel (var 0) (bvar 0)) (var 1))))",
            ),
        ),
        (
            "lo step, below",
            search(
                "(lt (var 2) (var 3)) (lt (sel (var 0) MID) (var 1))",
                "(all 0 (add MID 2) (lt (sel (var 0) (bvar 0)) (var 1)))",
            ),
        ),
        ("lo step, bounds", search("(lt (var 2) (var 3))", "(le (add MID 2) (var 3))")),
        (
            "hi step, above",
            search(
                "(lt (var 2) (var 3)) (not (lt (sel (var 0) MID) (var 1)))",
                "(all MID (len (var 0)) (lt (var 1) (sel (var 0) (bvar 0))))",
            ),
        ),
        ("hi step, bounds", search("(lt (var 2) (var 3))", "(lt (var 2) MID)")),
        (
            "frame",
            ob(
                store,
                "(all 0 (len (var 0)) (eq (sel (upd (var 0) (var 2) (var 1)) (bvar 0)) (sel (var 0) (bvar 0))))",
            ),
        ),
        ("store out of bounds", ob(store, "(eq (sel (upd (var 0) (var 2) (var 1)) (var 2)) (var 1))")),
        (
            "store extends an invariant",
            ob(
                &format!("{store} (all 0 (var 2) (lt (sel (var 0) (bvar 0)) 7)) (lt (var 1) 7)"),
                "(all 0 (add (var 2) 2) (lt (sel (upd (var 0) (var 2) (var 1)) (bvar 0)) 7))",
            ),
        ),
        ("element range", ob(store, "(le (add (sel (var 0) (var 2)) 1) 255)")),
        ("element of an unknown array", ob("(hasty (var 0) (arr 0 9))", "(le (sel (var 1) 0) 9)")),
        ("boolean", ob("(hasty (var 0) (int 0 1))", "(eq (var 0) 1)")),
        ("implication", ob("(imp (lt (var 0) 5) (lt (var 1) 5)) (lt (var 0) 6)", "(lt (var 1) 7)")),
        (
            "nested disjunctions",
            ob(
                "(or (eq (var 0) 1) (or (eq (var 0) 2) (and (eq (var 0) 3) (lt (var 1) 0))))",
                "(or (eq (var 0) 2) (eq (var 0) 1))",
            ),
        ),
        ("aeq", ob("(eq (len (var 0)) (len (var 1)))", "(aeq (var 0) (var 1))")),
        ("aeq of different stores", ob("", "(aeq (upd (var 0) 1 2) (upd (var 0) 1 3))")),
        (
            "congruence",
            ob("(eq (add (var 1) 1) (var 2))", "(eq (sel (var 0) (var 2)) (sel (var 0) (var 1)))"),
        ),
        (
            "quantifier with an offset",
            ob(
                "(all 1 (len (var 0)) (le (sel (var 0) (sub (bvar 0) 1)) (sel (var 0) (bvar 0)))) (lt 5 (len (var 0)))",
                "(lt (sel (var 0) 2) (sel (var 0) 4))",
            ),
        ),
        (
            "quantifier without an array",
            ob("(all 0 (var 0) (not (eq (bvar 0) (var 1))))", "(le (var 0) (var 1))"),
        ),
        (
            "exists",
            ob(
                "(le 0 (var 1)) (le (var 1) (var 0)) (eq (sel (var 2) (var 1)) 3)",
                "(not (all 0 (var 0) (not (eq (sel (var 2) (bvar 0)) 3))))",
            ),
        ),
        ("remainder", ob("", "(le 0 (mod (var 0) 10))")),
        ("negative division", ob("(eq (var 0) -7)", "(eq (div (var 0) 2) -4)")),
        (
            "product",
            ob("(hasty (var 0) (int -9 9)) (hasty (var 1) (int -9 9))", "(le 0 (mul (var 0) (var 1)))"),
        ),
        (
            "product overflows",
            ob(
                "(hasty (var 0) (int 0 18446744073709551615)) (hasty (var 1) (int 0 18446744073709551615))",
                "(le (mul (var 0) (var 1)) 18446744073709551615)",
            ),
        ),
        (
            "row and column",
            ob(CELL, "(lt (add (mul (var 0) (var 3)) (var 2)) (sub (mul (var 1) (var 3)) 1))"),
        ),
        (
            "sum of a loop",
            ob(
                "(eq (var 0) (mul (var 1) (var 2))) (eq (var 3) (add (var 0) (var 2))) (eq (var 4) (add (var 1) 2))",
                "(eq (var 3) (mul (var 4) (var 2)))",
            ),
        ),
        (
            "difference of squares",
            ob(
                "",
                "(eq (mul (add (var 0) (var 1)) (sub (var 0) (var 1))) (add (mul (var 0) (var 0)) (mul (var 1) (var 1))))",
            ),
        ),
        ("square", ob("", "(lt 0 (mul (var 0) (var 0)))")),
        ("signed product", ob(SIGNED, "(le (mul (var 0) (var 1)) 9999)")),
        (
            "product of bounds",
            ob(
                "(le (var 0) (var 2)) (le 0 (var 1)) (le (var 1) (var 3))",
                "(le (mul (var 0) (var 1)) (mul (var 2) (var 3)))",
            ),
        ),
        ("quotient", ob("(le 0 (var 0))", "(le 0 (div (var 0) (var 1)))")),
        (
            "signed quotient",
            ob(
                "(hasty (var 0) (int -128 127)) (hasty (var 1) (int -128 127)) (not (eq (var 1) 0))",
                "(le (div (var 0) (var 1)) 127)",
            ),
        ),
        ("remainder by a variable", ob("(le 0 (var 0))", "(lt (mod (var 0) (var 1)) (var 1))")),
        ("aeq is transitive", ob("(aeq (var 0) (var 1)) (aeq (var 1) (var 2))", "(aeq (var 0) (var 3))")),
        (
            "aeq from elements",
            ob(
                "(eq (len (var 0)) (len (var 1))) (all 1 (len (var 0)) (eq (sel (var 0) (bvar 0)) (sel (var 1) (bvar 0))))",
                "(aeq (var 0) (var 1))",
            ),
        ),
        (
            "aeq needs the length",
            ob(
                "(all 0 (len (var 0)) (eq (sel (var 0) (bvar 0)) (sel (var 1) (bvar 0))))",
                "(aeq (var 0) (var 1))",
            ),
        ),
        (
            "swap and swap back",
            ob(
                &format!(
                    "(le 0 (var 2)) (lt (var 2) (len (var 0))) (le 0 (var 3)) (aeq (var 1) {})",
                    swap(0)
                ),
                "(aeq (var 1) (var 0))",
            ),
        ),
        ("read outside", ob("(le (len (var 0)) (var 1))", "(eq (sel (var 0) (sub (var 1) 1)) 0)")),
        (
            "swap outside",
            ob(
                "(le 0 (var 2)) (lt (var 2) (len (var 0))) (le 0 (var 3))",
                &format!("(perm {} (var 0))", swap(0)),
            ),
        ),
        (
            "swap with another value",
            ob(
                &format!("{INSIDE} (eq (var 4) (sel (var 0) (var 3)))"),
                "(perm (upd (upd (var 0) (var 2) (sel (var 0) (var 3))) (var 3) (var 4)) (var 0))",
            ),
        ),
        ("perm of one write", ob(INSIDE, "(perm (upd (var 0) (var 2) (var 3)) (var 0))")),
        ("perm is transitive", ob("(perm (var 0) (var 1)) (perm (var 2) (var 3))", "(perm (var 0) (var 3))")),
        // Row 3 of the second column would get a 0 instead of the value of row 2.
        (
            "swap of rows outside of the second column",
            ob(
                &format!("{INSIDE} (lt (var 2) (len (var 1)))"),
                &format!("(perm {} (cols (var 0) (var 1)))", swap_rows()),
            ),
        ),
        (
            "swap of rows outside of the first column",
            ob(
                &format!("(le 0 (var 2)) (le 0 (var 3)) {INSIDE_1}"),
                &format!("(perm {} (cols (var 0) (var 1)))", swap_rows()),
            ),
        ),
        (
            "swap in one column",
            ob(
                &format!("{INSIDE} {INSIDE_1}"),
                &format!("(perm (cols {} (var 1)) (cols (var 0) (var 1)))", swap(0)),
            ),
        ),
        (
            "every column rearranged on its own",
            ob(
                "(perm (var 0) (var 5)) (perm (var 1) (var 6))",
                "(perm (cols (var 0) (var 1)) (cols (var 5) (var 6)))",
            ),
        ),
        (
            "perm of tables with columns in another order",
            ob("", "(perm (cols (var 0) (var 1)) (cols (var 1) (var 0)))"),
        ),
        (
            "perm of tables says nothing about the length of the second columns",
            ob("(perm (cols (var 0) (var 1)) (cols (var 5) (var 6)))", "(eq (len (var 1)) (len (var 6)))"),
        ),
        (
            "perm of tables by positions, for one column",
            ob(&positions(""), "(perm (cols (var 0) (var 5)) (cols (var 1) (var 6)))"),
        ),
        ("perm isn't equality", ob("(perm (var 0) (var 1))", "(aeq (var 0) (var 1))")),
        ("equal lengths aren't enough", ob("(eq (len (var 0)) (len (var 1)))", "(perm (var 0) (var 1))")),
    ]
}

#[test]
fn proves_the_valid_obligations() {
    let mut missed = vec![];
    for (name, ob) in valid() {
        match prove(&ob, &Limits::default()) {
            Outcome::Proved(cert) => assert!(check(&ob, &cert)),
            failed => missed.push(format!("{name}: {failed:?}")),
        }
    }
    assert!(missed.is_empty(), "{}", missed.join("\n"));
}

/// What `trothck vcgen` printed for insertion sort, partition, reverse and a remainder with a sign, the goals that say that
/// sorting programs keep a permutation, and two goals of a parser and a lexer with a hundred hypotheses that don't matter.
fn real() -> Vec<Ob> {
    parse(include_str!("obligations.txt")).unwrap().iter().map(|s| Ob::read(s).unwrap()).collect()
}

#[test]
fn proves_real_obligations() {
    for ob in real() {
        assert!(matches!(prove(&ob, &Limits::default()), Outcome::Proved(_)), "{} {}", ob.kind, ob.goal);
    }
}

/// Many calls that each leave an array as it is, with elements read in between. Only the last call matters.
#[test]
fn unchanged_by_many_calls() {
    let mut hyps = "(hasty (var 0) (arr -100 100)) (le 1000 (len (var 0)))".to_string();
    for call in 1..=40 {
        let before = call - 1;
        hyps += &format!("(hasty (var {call}) (arr -100 100)) (eq (len (var {call})) (len (var {before})))");
        hyps += &format!(
            "(all 0 (len (var {before})) (eq (sel (var {call}) (bvar 0)) (sel (var {before}) (bvar 0))))"
        );
        for i in 0..5 {
            hyps += &format!("(not (lt (sel (var {call}) {}) 0))", 5 * call + i);
        }
    }
    let ob = ob(&hyps, "(eq (sel (var 40) 300) (sel (var 39) 300))");
    assert!(matches!(prove(&ob, &Limits::default()), Outcome::Proved(_)));
}

/// `cargo test --release -p troth-prover -- --ignored --nocapture`
#[test]
#[ignore = "prints times"]
fn timing() {
    let table = valid().into_iter().chain(invalid()).map(|(name, ob)| (name.to_string(), ob));
    let mut times: Vec<_> = real()
        .into_iter()
        .enumerate()
        .map(|(n, ob)| (format!("real {n}, {}", ob.kind), ob))
        .chain(table)
        .map(|(name, ob)| {
            let start = std::time::Instant::now();
            prove(&ob, &Limits::default());
            (start.elapsed(), ob.hyps.len(), name)
        })
        .collect();
    times.sort();
    println!("median of {}: {:?}", times.len(), times[times.len() / 2].0);
    for (time, hyps, name) in times.iter().rev().take(6) {
        println!("{time:?}, {hyps} hypotheses: {name}");
    }
}

#[test]
fn fails_on_the_invalid_obligations() {
    for (name, ob) in invalid() {
        let outcome = prove(&ob, &Limits::default());
        assert!(
            matches!(outcome, Outcome::Failed { model: Some(_), reason: Reason::Saturated }),
            "{name}: {outcome:?}"
        );
    }
}

// ---- Meaning, after `Semantics.lean` ----

#[derive(Clone, Debug, PartialEq)]
enum Val {
    Int(Int),
    Arr(Vec<Int>),
}

fn int(v: Val) -> Int {
    if let Val::Int(n) = v { n } else { 0 }
}
fn arr(v: Val) -> Vec<Int> {
    if let Val::Arr(xs) = v { xs } else { vec![] }
}

struct Env<'a> {
    vars: &'a [Val],
    /// The quotient and remainder of a division by 0. Really 0 and the dividend.
    by_zero: &'a dyn std::ops::Fn(Int) -> [Int; 2],
}

fn term(t: &Term, env: &Env, bound: &[Int]) -> Val {
    let eval = |t: &Term| term(t, env, bound);
    let at = |i: &Term| usize::try_from(int(eval(i))).unwrap_or(usize::MAX);
    match t {
        Term::Lit(n) => Val::Int(*n),
        Term::Var(x) => env.vars[*x as usize].clone(),
        // Innermost first in Lean, last here.
        Term::BVar(i) => Val::Int(bound[bound.len() - 1 - *i as usize]),
        Term::Bin(op, a, b) => {
            let (a, b) = (int(eval(a)), int(eval(b)));
            Val::Int(match op {
                Op::Add => a + b,
                Op::Sub => a - b,
                Op::Mul => a * b,
                Op::Div => a.checked_div(b).unwrap_or_else(|| (env.by_zero)(a)[0]),
                Op::Mod => a.checked_rem(b).unwrap_or_else(|| (env.by_zero)(a)[1]),
            })
        }
        Term::Len(a) => Val::Int(arr(eval(a)).len() as Int),
        Term::Sel(a, i) => Val::Int(arr(eval(a)).get(at(i)).copied().unwrap_or(0)),
        Term::Upd(a, i, v) => {
            let mut xs = arr(eval(a));
            if let Some(x) = xs.get_mut(at(i)) {
                *x = int(eval(v));
            }
            Val::Arr(xs)
        }
    }
}

fn form(p: &Form, env: &Env, bound: &mut Vec<Int>) -> bool {
    match p {
        Form::Lit(b) => *b,
        Form::Cmp(c, a, b) => {
            let (a, b) = (int(term(a, env, bound)), int(term(b, env, bound)));
            match c {
                Cmp::Le => a <= b,
                Cmp::Lt => a < b,
                Cmp::Eq => a == b,
            }
        }
        Form::AEq(a, b) => arr(term(a, env, bound)) == arr(term(b, env, bound)),
        Form::Perm(a, b) => {
            let rows = |table: &[Term]| {
                let columns: Vec<_> = table.iter().map(|a| arr(term(a, env, bound))).collect();
                let row = |i: usize| -> Vec<Int> {
                    columns.iter().map(|c| c.get(i).copied().unwrap_or(0)).collect()
                };
                let mut rows: Vec<_> = (0..columns.first().map_or(0, Vec::len)).map(row).collect();
                rows.sort();
                rows
            };
            rows(a) == rows(b)
        }
        Form::HasTy(t, ty) => match (term(t, env, bound), ty) {
            (Val::Int(n), Ty::Int(lo, hi)) => (*lo..=*hi).contains(&n),
            (Val::Arr(xs), Ty::Arr(lo, hi)) => xs.iter().all(|n| (*lo..=*hi).contains(n)),
            _ => false,
        },
        Form::Not(p) => !form(p, env, bound),
        Form::And(p, q) => form(p, env, bound) && form(q, env, bound),
        Form::Or(p, q) => form(p, env, bound) || form(q, env, bound),
        Form::Imp(p, q) => !form(p, env, bound) || form(q, env, bound),
        Form::All(lo, hi, p) => {
            let (lo, hi) = (int(term(lo, env, bound)), int(term(hi, env, bound)));
            (lo..hi).all(|k| {
                bound.push(k);
                let ok = form(p, env, bound);
                bound.pop();
                ok
            })
        }
    }
}

fn holds(ob: &Ob, env: &Env) -> bool {
    !ob.hyps.iter().all(|p| form(p, env, &mut vec![])) || form(&ob.goal, env, &mut vec![])
}

fn is_valid(ob: &Ob, domain: &[Vec<Val>]) -> bool {
    domain.iter().all(|vars| holds(ob, &Env { vars, by_zero: &|a| [0, a] }))
}

/// Whether the obligation depends on the result of a division by 0, about which no certificate rule
/// says anything. The rules are also sound for the results tried here, so there is no certificate if
/// one of those makes it false.
fn beyond_the_rules(ob: &Ob, domain: &[Vec<Val>]) -> bool {
    (0..60).any(|n: Int| {
        let by_zero = |a: Int| {
            if n < 24 { [n - 12, 12 - n] } else { [(a * 7 + n) * n % 13 - 6, (a * 3 + n) * n % 11 - 5] }
        };
        domain.iter().any(|vars| !holds(ob, &Env { vars, by_zero: &by_zero }))
    })
}

// ---- Random obligations ----

/// xorshift64*
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        (self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 32) % n
    }
    fn pick<'a, T>(&mut self, xs: &'a [T]) -> &'a T {
        &xs[self.below(xs.len() as u64) as usize]
    }
}

/// Variables 0 to 2 are integers from -2 to 2. With arrays, 3 and 4 are arrays of at most two
/// elements from 0 to 1.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Kind {
    Linear,
    Products,
    Arrays,
    /// Arrays with `perm`.
    Perms,
    /// The same with tables of two columns.
    Tables,
}

impl Kind {
    fn has_arrays(self) -> bool {
        matches!(self, Kind::Arrays | Kind::Perms | Kind::Tables)
    }
}

struct Gen {
    rng: Rng,
    kind: Kind,
}

impl Gen {
    fn term(&mut self, depth: u32, bound: u32) -> String {
        let leaf = depth == 0 || self.rng.below(3) == 0;
        match self.rng.below(if leaf { 5 } else { 12 }) {
            0 | 1 => format!("{}", self.rng.below(6) as i64 - 2),
            2 if bound > 0 => format!("(bvar {})", self.rng.below(bound.into())),
            2..=4 => format!("(var {})", self.rng.below(3)),
            5 | 6 => format!("(add {} {})", self.term(depth - 1, bound), self.term(depth - 1, bound)),
            7 => format!("(sub {} {})", self.term(depth - 1, bound), self.term(depth - 1, bound)),
            8 if self.kind == Kind::Products => {
                format!("(mul {} {})", self.term(depth - 1, bound), self.term(depth - 1, bound))
            }
            8 => format!("(mul {} {})", self.rng.below(7) as i64 - 3, self.term(depth - 1, bound)),
            9 if self.kind.has_arrays() => format!("(len {})", self.array(depth - 1, bound)),
            10 | 11 if self.kind.has_arrays() => {
                format!("(sel {} {})", self.array(depth - 1, bound), self.term(depth - 1, bound))
            }
            n @ (9 | 10) => {
                let a = self.term(depth - 1, bound);
                let d = if self.kind == Kind::Products {
                    self.term(depth - 1, bound)
                } else {
                    format!("{}", 1 + self.rng.below(3))
                };
                format!("({} {a} {d})", if n == 9 { "div" } else { "mod" })
            }
            _ => format!("(add {} 1)", self.term(depth - 1, bound)),
        }
    }

    fn array(&mut self, depth: u32, bound: u32) -> String {
        if depth > 0 && matches!(self.kind, Kind::Perms | Kind::Tables) && self.rng.below(3) == 0 {
            let a = self.array(depth - 1, bound);
            let (i, j) = (self.term(0, bound), self.term(0, bound));
            return format!("(upd (upd {a} {i} (sel {a} {j})) {j} (sel {a} {i}))");
        }
        if depth > 0 && self.rng.below(3) == 0 {
            let a = self.array(depth - 1, bound);
            return format!("(upd {a} {} {})", self.term(depth - 1, bound), self.term(depth - 1, bound));
        }
        format!("(var {})", 3 + self.rng.below(2))
    }

    /// A table. Often a swap of the rows in the other one, if there is one.
    fn table(&mut self, other: Option<&[String; 2]>, bound: u32) -> [String; 2] {
        let [a, b] = match other {
            Some(other) if self.rng.below(3) != 0 => other.clone(),
            _ => [self.array(1, bound), self.array(1, bound)],
        };
        if other.is_none() || self.rng.below(4) == 0 {
            return [a, b];
        }
        let (i, j) = (self.term(0, bound), self.term(0, bound));
        [a, b].map(|a| format!("(upd (upd {a} {i} (sel {a} {j})) {j} (sel {a} {i}))"))
    }

    fn form(&mut self, depth: u32, bound: u32) -> String {
        if depth == 0 || self.rng.below(3) == 0 {
            if self.kind.has_arrays() && self.rng.below(5) == 0 {
                return format!("(aeq {} {})", self.array(1, bound), self.array(1, bound));
            }
            if self.kind == Kind::Perms && self.rng.below(2) == 0 {
                return format!("(perm {} {})", self.array(1, bound), self.array(1, bound));
            }
            if self.kind == Kind::Tables && self.rng.below(2) == 0 {
                let b = self.table(None, bound);
                let a = self.table(Some(&b), bound);
                return format!("(perm (cols {} {}) (cols {} {}))", a[0], a[1], b[0], b[1]);
            }
            let c = *self.rng.pick(&["le", "lt", "eq"]);
            return format!("({c} {} {})", self.term(2, bound), self.term(2, bound));
        }
        match self.rng.below(6) {
            0 => format!("(not {})", self.form(depth - 1, bound)),
            1 if bound < 2 => {
                let (lo, hi) = (self.term(0, bound), self.term(1, bound));
                format!("(all {lo} {hi} {})", self.form(depth - 1, bound + 1))
            }
            n => {
                let c = ["and", "or", "imp"][n as usize % 3];
                format!("({c} {} {})", self.form(depth - 1, bound), self.form(depth - 1, bound))
            }
        }
    }

    fn ob(&mut self) -> Ob {
        let mut hyps = String::new();
        for x in 0..3 {
            hyps += &format!("(hasty (var {x}) (int -2 2))");
        }
        if self.kind.has_arrays() {
            for x in 3..5 {
                hyps += &format!("(hasty (var {x}) (arr 0 1)) (le (len (var {x})) 2)");
            }
        }
        for _ in 0..1 + self.rng.below(3) {
            hyps += &self.form(2, 0);
        }
        ob(&hyps, &self.form(2, 0))
    }
}

/// Every assignment that satisfies the ranges.
fn domain(kind: Kind) -> Vec<Vec<Val>> {
    let ints: Vec<Val> = (-2..=2).map(Val::Int).collect();
    let mut lists = vec![vec![]];
    for n in 0..2 {
        let longer: Vec<Vec<Int>> = lists
            .iter()
            .filter(|l| l.len() == n)
            .flat_map(|l| [0, 1].map(|x| [&l[..], &[x]].concat()))
            .collect();
        lists.extend(longer);
    }
    let lists: Vec<Val> = lists.into_iter().map(Val::Arr).collect();
    let mut all = vec![vec![]];
    for x in 0..if kind.has_arrays() { 5 } else { 3 } {
        let choices = if x < 3 { &ints } else { &lists };
        all = all
            .iter()
            .flat_map(|vars| choices.iter().map(move |v| [&vars[..], std::slice::from_ref(v)].concat()))
            .collect();
    }
    all
}

/// Atoms of a closed branch stay in the tableau. These once got into an integer cut.
#[test]
fn closed_branches_leave_no_trace() {
    let ranges = "(hasty (var 0) (int -2 2)) (hasty (var 1) (int -2 2)) (hasty (var 2) (int -2 2))";
    for (hyps, goal) in [
        (
            "(all 3 (mod (var 1) 1) (lt 3 (var 1)))",
            "(and (all (var 1) 2 (le (mod (add (bvar 0) 2) 2) (add 1 1))) (le (mod (mod (var 1) 2) 1) (var 2)))",
        ),
        (
            "(lt (var 0) (mod (var 2) 3)) (eq (mod (add (var 2) (var 0)) 3) (div -2 1))",
            "(and (all (var 0) (var 2) (lt (mul -2 (add (var 2) (var 1))) (mod (add (bvar 0) (var 2)) 3)))
                (le (sub (var 2) (mul (var 2) 0)) (add (var 0) (mod 3 1))))",
        ),
    ] {
        let ob = ob(&format!("{ranges} {hyps}"), goal);
        let proved = matches!(prove(&ob, &Limits::default()), Outcome::Proved(_));
        assert_eq!(proved, is_valid(&ob, &domain(Kind::Linear)));
    }
}

/// Returns how many obligations should have been proved but weren't, and those that were.
fn fuzz(seed: u64, count: usize, kind: Kind) -> (usize, Vec<(Ob, Cert)>) {
    const THREADS: usize = 4;
    std::thread::scope(|s| {
        let part = |i| s.spawn(move || fuzz_part(seed + ((i as u64) << 32), count / THREADS, kind));
        let parts: Vec<_> = (0..THREADS).map(part).collect();
        parts
            .into_iter()
            .map(|p| p.join().unwrap())
            .fold((0, vec![]), |(m, a), (n, b)| (m + n, [a, b].concat()))
    })
}

fn fuzz_part(seed: u64, count: usize, kind: Kind) -> (usize, Vec<(Ob, Cert)>) {
    let mut random = Gen { rng: Rng(seed), kind };
    let domain = domain(kind);
    let (mut valid, mut proofs, mut missed, mut hopeless) = (0, vec![], 0, 0);
    for _ in 0..count {
        let ob = random.ob();
        let is_valid = is_valid(&ob, &domain);
        valid += usize::from(is_valid);
        let text = || {
            let hyps: Vec<_> = ob.hyps.iter().map(|p| p.to_string()).collect();
            format!("{} |- {}", hyps.join(" "), ob.goal)
        };
        match prove(&ob, &Limits { steps: 20_000_000 }) {
            Outcome::Proved(cert) => {
                assert!(is_valid, "proved an invalid obligation: {}", text());
                proofs.push((ob, cert));
            }
            Outcome::Failed { model, reason } => {
                assert!(
                    reason != Reason::Saturated || model.is_some(),
                    "own certificate rejected: {}",
                    text()
                );
                if is_valid && beyond_the_rules(&ob, &domain) {
                    hopeless += 1;
                } else if is_valid {
                    missed += 1;
                    if std::env::var_os("MISSES").is_some() {
                        println!("{reason:?} {model:?}\n  {}", text());
                    }
                }
            }
        }
    }
    let proved = proofs.len();
    println!(
        "{kind:?}: {count} obligations, {valid} valid, {proved} proved, {hopeless} have no certificate, {missed} missed"
    );
    (missed, proofs)
}

#[test]
fn arithmetic_is_sound_and_nearly_complete() {
    let (missed, proofs) = fuzz(1, 4000, Kind::Linear);
    assert!(missed * 100 <= proofs.len());
}

#[test]
fn products_are_sound() {
    // The rules say little about products, so many valid obligations have no certificate.
    let (missed, proofs) = fuzz(5, 4000, Kind::Products);
    assert!(missed * 10 <= proofs.len());
}

#[test]
fn arrays_are_sound() {
    let (missed, proofs) = fuzz(2, 1500, Kind::Arrays);
    assert!(missed * 100 <= proofs.len());
}

#[test]
fn permutations_of_tables_are_sound() {
    let (missed, proofs) = fuzz(10, 1500, Kind::Tables);
    assert!(missed * 10 <= proofs.len());
}

#[test]
fn permutations_are_sound() {
    // Some goals need more than swaps, such as counting the elements, or that both sides are equal
    // although no known fact or write connects them.
    let (missed, proofs) = fuzz(3, 1500, Kind::Perms);
    assert!(missed * 10 <= proofs.len());
}

/// `p` with its condition number `n` replaced by `true`, if it has that many.
fn without(p: &Form, n: &mut usize) -> Form {
    match p {
        Form::And(p, q) => Form::And(Box::new(without(p, n)), Box::new(without(q, n))),
        Form::All(lo, hi, p) => Form::All(lo.clone(), hi.clone(), Box::new(without(p, n))),
        _ => {
            *n = n.wrapping_sub(1);
            if *n == usize::MAX { Form::Lit(true) } else { p.clone() }
        }
    }
}

/// `permindex` for two columns, on all arrays with up to two elements, which can have different lengths. It is true, and each
/// of its conditions has to be there. Both checkers accept the certificate that has all of them, and none that lacks one.
#[test]
fn positions_need_every_condition() {
    let lists = |values: std::ops::Range<Int>| -> Vec<Val> {
        let one = values.clone().map(|x| vec![x]);
        let two = values.clone().flat_map(|x| values.clone().map(move |y| vec![x, y]));
        [vec![]].into_iter().chain(one).chain(two).map(Val::Arr).collect()
    };
    let (columns, places) = (lists(0..2), lists(-1..3));
    let mut domain: Vec<Vec<Val>> = vec![vec![]];
    for choices in [&columns, &columns, &columns, &columns, &places] {
        domain = domain
            .iter()
            .flat_map(|vars| choices.iter().map(move |v| [&vars[..], std::slice::from_ref(v)].concat()))
            .collect();
    }
    let place = "(sel (var 4) (bvar 0))";
    let all = format!(
        "(and (eq (len (var 0)) (len (var 2))) (and (all 0 (len (var 0))
            (and (and (and (le 0 {place}) (lt {place} (len (var 2))))
            (eq (sel (var 0) (bvar 0)) (sel (var 2) {place}))) (eq (sel (var 1) (bvar 0)) (sel (var 3) {place}))))
            (all 0 (len (var 0)) (all 0 (bvar 0) (not (eq {place} (sel (var 4) (bvar 1))))))))"
    );
    let Ob { goal: all, .. } = ob("", &all);
    let goal = Form::Perm([0, 1].map(Term::Var).into(), [2, 3].map(Term::Var).into());
    let lemma = Lemma::PermIndex([0, 1].map(Term::Var).into(), [2, 3].map(Term::Var).into(), Term::Var(4));
    let premise = Cert::Contra(3, 0);
    let cert = Cert::Lem(lemma, Box::new(Cert::Cases(2, Box::new(premise), Box::new(Cert::Contra(1, 3)))));
    let mut obs = vec![];
    // The length, two bounds, two columns, and that no place is there twice. The last one is left as it is.
    for n in 0..7 {
        let hyps = vec![without(&all, &mut n.clone())];
        let ob = Ob { func: 0, label: 0, kind: "test".into(), hyps, goal: goal.clone(), vars: vec![] };
        assert_eq!(is_valid(&ob, &domain), n == 6, "without condition {n}");
        assert_eq!(check(&ob, &cert), n == 6, "without condition {n}");
        obs.push(format!("(ob 0 0 test ({}) {} ())\n", ob.hyps[0], ob.goal));
    }
    let verdicts = trothck("refute", &[&obs.concat(), &format!("(certs {})", format!(" {cert}").repeat(7))]);
    let accepted: Vec<bool> = verdicts.iter().map(|v| v.to_string().ends_with(" ok)")).collect();
    assert_eq!(accepted, [false, false, false, false, false, false, true]);
}

// ---- Forged certificates ----

fn perturb_term(t: &mut Term, rng: &mut Rng) {
    *t = match rng.below(4) {
        0 => Term::Lit(rng.below(5) as Int - 2),
        1 => Term::Var(rng.below(6) as Var),
        2 => Term::BVar(0),
        _ => Term::Bin(Op::Add, Box::new(t.clone()), Box::new(Term::Lit(1))),
    };
}

fn perturb_table(table: &mut Table, rng: &mut Rng) {
    let n = rng.below(table.len() as u64 + 1) as usize;
    match table.get_mut(n) {
        Some(a) if rng.below(3) != 0 => perturb_term(a, rng),
        Some(_) => drop(table.remove(n)),
        None => table.push(Term::Var(3 + rng.below(2) as Var)),
    }
}

fn perturb(cert: &mut Cert, rng: &mut Rng) {
    let shift =
        |i: &mut u32, rng: &mut Rng| *i = if rng.below(2) == 0 { *i + 1 } else { i.saturating_sub(1) };
    let here = rng.below(4) == 0;
    match cert {
        Cert::Lin(sum) if sum.is_empty() => {}
        Cert::Lin(sum) => {
            let n = rng.below(sum.len() as u64) as usize;
            match rng.below(5) {
                0 => shift(&mut sum[n].0, rng),
                1 => sum[n].1 = sum[n].1.wrapping_add(1),
                2 => sum[n].1 = sum[n].1.wrapping_sub(1),
                3 => sum[n].1 = sum[n].1.wrapping_neg(),
                _ => drop(sum.remove(n)),
            }
        }
        Cert::Contra(n, m) => {
            if rng.below(3) == 0 {
                std::mem::swap(n, m);
            } else {
                shift(if rng.below(2) == 0 { n } else { m }, rng);
            }
        }
        // Drop a step, so that later numbers are off.
        Cert::Expand(_, c)
        | Cert::Inst(_, _, c)
        | Cert::Skolem(_, c)
        | Cert::Elem(_, _, c)
        | Cert::Lem(_, c)
        | Cert::Cases(_, _, c)
        | Cert::Split(_, _, c)
            if here && rng.below(3) == 0 =>
        {
            *cert = (**c).clone();
        }
        Cert::Expand(n, c) | Cert::Skolem(n, c) => {
            if here {
                shift(n, rng)
            } else {
                perturb(c, rng)
            }
        }
        Cert::Inst(n, t, c) | Cert::Elem(n, t, c) => match (here, rng.below(2)) {
            (true, 0) => shift(n, rng),
            (true, _) => perturb_term(t, rng),
            _ => perturb(c, rng),
        },
        Cert::Cases(n, c, d) => match (here, rng.below(2)) {
            (true, 0) => shift(n, rng),
            (true, _) => std::mem::swap(c, d),
            (_, side) => perturb(if side == 0 { c } else { d }, rng),
        },
        Cert::Split(p, c, d) => match (here, rng.below(2)) {
            (true, 0) => *p = Form::Not(Box::new(p.clone())),
            (true, _) => std::mem::swap(c, d),
            (_, side) => perturb(if side == 0 { c } else { d }, rng),
        },
        Cert::Lem(l, c) => match (here, l) {
            (true, Lemma::SelUpd(a, i, v, j)) => perturb_term([a, i, v, j][rng.below(4) as usize], rng),
            (
                true,
                Lemma::CongSel(a, b, d)
                | Lemma::CongArr(a, b, d)
                | Lemma::MulMono(a, b, d)
                | Lemma::MulCong(a, b, d)
                | Lemma::AEqTrans(a, b, d),
            ) => {
                perturb_term([a, b, d][rng.below(3) as usize], rng);
            }
            (true, Lemma::DivVar(a, b) | Lemma::SelOut(a, b) | Lemma::AEqExt(a, b)) => {
                perturb_term([a, b][rng.below(2) as usize], rng);
            }
            (true, Lemma::PermEq(a, b) | Lemma::PermLen(a, b)) => {
                perturb_table([a, b][rng.below(2) as usize], rng);
            }
            (true, Lemma::PermTrans(a, b, d)) => perturb_table([a, b, d][rng.below(3) as usize], rng),
            (true, Lemma::PermSwap(a, i, j)) => match rng.below(3) {
                0 => perturb_table(a, rng),
                n => perturb_term([i, j][n as usize - 1], rng),
            },
            (true, Lemma::PermIndex(a, b, p)) => match rng.below(3) {
                0 => perturb_term(p, rng),
                n => perturb_table([a, b][n as usize - 1], rng),
            },
            (true, Lemma::Div(_, d)) => *d -= 1,
            (true, Lemma::AEqRefl(a)) => perturb_term(a, rng),
            _ => perturb(c, rng),
        },
    }
}

/// Changes one number or comparison, if there is one.
fn perturb_ob(ob: &Ob, rng: &mut Rng) -> Ob {
    let hyps: Vec<_> = ob.hyps.iter().map(|p| p.to_string()).collect();
    let text = format!("(ob 0 0 test ({}) {} ())", hyps.join(" "), ob.goal);
    for _ in 0..100 {
        let mut words: Vec<String> =
            text.replace('(', "( ").replace(')', " )").split(' ').map(String::from).collect();
        let n = rng.below(words.len() as u64 - 4) as usize + 4;
        let new = match (words[n - 1].as_str(), words[n].as_str()) {
            (_, "le") => "lt".into(),
            (_, "lt" | "eq") => "le".into(),
            ("var" | "bvar", _) => continue,
            (_, w) => match w.parse::<Int>() {
                Ok(k) => (k + rng.below(3) as Int - 1).to_string(),
                Err(_) => continue,
            },
        };
        words[n] = new;
        return Ob::read(&parse(&words.join(" ")).unwrap()[0]).unwrap();
    }
    ob.clone()
}

#[test]
fn forged_certificates_prove_nothing_invalid() {
    let mut rng = Rng(3);
    let mut proofs = vec![];
    for (_, ob) in valid() {
        if let Outcome::Proved(cert) = prove(&ob, &Limits { steps: 20_000_000 }) {
            proofs.push(cert);
        }
    }
    for (name, ob) in invalid() {
        for cert in &proofs {
            assert!(!check(&ob, cert), "{name}: {cert}");
            for _ in 0..50 {
                let mut cert = cert.clone();
                (0..1 + rng.below(3)).for_each(|_| perturb(&mut cert, &mut rng));
                assert!(!check(&ob, &cert), "{name}: {cert}");
            }
        }
    }
}

/// On random obligations, whatever is accepted has to be valid.
fn forge(kind: Kind) {
    let mut rng = Rng(3);
    let (domain, mut accepted, mut rejected, mut invalid) = (domain(kind), 0, 0, 0);
    for (ob, cert) in fuzz(4, 300, kind).1 {
        for n in 0..12 {
            let mut ob = ob.clone();
            for _ in 0..if n % 3 == 0 { 0 } else { 8 } {
                if is_valid(&ob, &domain) {
                    ob = perturb_ob(&ob, &mut rng);
                }
            }
            let mut cert = cert.clone();
            if n % 3 != 1 {
                perturb(&mut cert, &mut rng);
            }
            let is_valid = is_valid(&ob, &domain);
            invalid += usize::from(!is_valid);
            if check(&ob, &cert) {
                accepted += 1;
                assert!(is_valid, "{ob:?} {cert}");
            } else {
                rejected += 1;
            }
        }
    }
    println!(
        "{kind:?}: {accepted} forged certificates accepted, all for valid obligations; {rejected} rejected; {invalid} of the obligations were invalid"
    );
}

#[test]
fn forged_certificates_for_linear_goals() {
    forge(Kind::Linear);
}

#[test]
fn forged_certificates_for_products() {
    forge(Kind::Products);
}

#[test]
fn forged_certificates_for_arrays() {
    forge(Kind::Arrays);
}

#[test]
fn forged_certificates_for_permutations_of_tables() {
    forge(Kind::Tables);
}

#[test]
fn forged_certificates_for_permutations() {
    forge(Kind::Perms);
}

#[test]
fn hostile_input_does_not_panic() {
    let deep = |n: u32| {
        let sum = (0..n).fold(Term::Var(0), |t, _| Term::Bin(Op::Add, Box::new(t), Box::new(Term::Lit(1))));
        let goal = Form::Cmp(Cmp::Lt, Term::Var(0), sum);
        let nots = (0..2 * (n / 2)).fold(goal.clone(), |p, _| Form::Not(Box::new(p)));
        let ors = (0..n).fold(goal.clone(), |p, _| Form::Or(Box::new(p), Box::new(Form::Lit(false))));
        for goal in [goal, nots, ors] {
            let ob = Ob { func: 0, label: 0, kind: String::new(), hyps: vec![], goal, vars: vec![] };
            let outcome = prove(&ob, &Limits::default());
            match n {
                10 => assert!(matches!(outcome, Outcome::Proved(_)), "{outcome:?}"),
                5000 => assert_eq!(outcome, Outcome::Failed { model: None, reason: Reason::Timeout }),
                _ => {}
            }
            assert!(!check(&ob, &Cert::Contra(7, 7)));
        }
    };
    [10, 500, 900].into_iter().for_each(deep);
    // Dropping the deepest one overflows the usual stack, whatever `prove` does.
    std::thread::Builder::new().stack_size(64 << 20).spawn(move || deep(5000)).unwrap().join().unwrap();

    // Every one of these is a real case split.
    let splits: String = (0..250).map(|x| format!("(or (lt (var {x}) 0) (lt 0 (var {x})))")).collect();
    let outcome = prove(&ob(&splits, "false"), &Limits::default());
    assert_eq!(outcome, Outcome::Failed { model: None, reason: Reason::Timeout });

    let max = Int::MAX;
    let min = Int::MIN;
    for (hyps, goal) in [
        (
            format!("(le (var 0) {max}) (le {min} (var 0))"),
            format!("(le (mul {max} (var 0)) (mul {min} (var 0)))"),
        ),
        (format!("(lt (mul {min} (var 0)) (mul {min} (var 1)))"), format!("(le (sub {min} (var 0)) {max})")),
        (format!("(eq (mul {max} (var 0)) (add (mul {min} (var 1)) 1))"), "false".into()),
        (format!("(all {min} {max} (le (bvar 0) (var 0)))"), format!("(eq (div {min} -1) (mod {min} 0))")),
        ("(eq (var 4294967295) 0)".into(), "(all 0 5 (lt (bvar 0) (var 4294967295)))".into()),
        (
            "(all 0 5 (lt (bvar 3) (sel (bvar 0) (bvar 7)))) (hasty 7 (arr 0 1)) (aeq 1 (bvar 1))".into(),
            "(hasty (var 0) (int 5 -5))".into(),
        ),
        (
            "(not (all 0 5 (aeq (bvar 0) (bvar 1)))) (eq (sel 3 (bvar 0)) (len 7))".into(),
            "(aeq (len 5) (sel (add 1 2) 3))".into(),
        ),
    ] {
        let outcome = prove(&ob(&hyps, &goal), &Limits::default());
        assert!(matches!(outcome, Outcome::Failed { .. }), "{goal}: {outcome:?}");
    }
}

#[test]
fn large_products_are_no_trouble() {
    let mul = |a: Term, b: Term| Term::Bin(Op::Mul, Box::new(a), Box::new(b));
    fn balanced(first: Var, depth: u32) -> Term {
        if depth == 0 {
            return Term::Var(first);
        }
        let halves = [first, first + (1 << (depth - 1))].map(|x| Box::new(balanced(x, depth - 1)));
        let [a, b] = halves;
        Term::Bin(Op::Mul, a, b)
    }
    let sum = |first: Var| {
        let add = |t, x| Term::Bin(Op::Add, Box::new(t), Box::new(Term::Var(x)));
        (first + 1..first + 8).fold(Term::Var(first), add)
    };
    let chain = |t: Term| (0..900).fold(t, |t, x| mul(t, Term::Var(x % 5)));
    let large = mul(sum(0), mul(sum(10), Term::Bin(Op::Add, Box::new(sum(20)), Box::new(sum(30)))));
    for (t, cost) in [
        (balanced(0, 14), "balanced"),
        (chain(Term::Var(0)), "chain"),
        (chain(mul(sum(0), sum(10))), "chain of sums"),
        (chain(large), "chain of a product that isn't multiplied out"),
    ] {
        let start = std::time::Instant::now();
        let goal = Form::Cmp(Cmp::Le, Term::Lit(0), t);
        let ob = Ob { func: 0, label: 0, kind: String::new(), hyps: vec![], goal, vars: vec![] };
        let outcome = prove(&ob, &Limits::default());
        println!("{cost}: {:?}", start.elapsed());
        assert!(matches!(outcome, Outcome::Failed { .. }), "{cost}: {outcome:?}");
    }
}

#[test]
fn limits_are_kept_and_outcomes_repeat() {
    let tight = Limits { steps: 200 };
    for (_, ob) in valid() {
        assert_eq!(prove(&ob, &Limits::default()), prove(&ob, &Limits::default()));
        if let Outcome::Failed { reason, .. } = prove(&ob, &tight) {
            assert_eq!(reason, Reason::Timeout);
        }
    }
}

/// Ill-typed, out of scope and with numbers at the limits.
fn garbage_term(rng: &mut Rng, depth: u32) -> Term {
    const NUMBERS: [Int; 10] = [Int::MIN, Int::MIN + 1, Int::MAX, 1 << 126, 1 << 64, -(1 << 64), 0, 1, -1, 7];
    let sub = |rng: &mut Rng| Box::new(garbage_term(rng, depth.saturating_sub(1)));
    match rng.below(if depth == 0 { 4 } else { 10 }) {
        0 => Term::Lit(*rng.pick(&NUMBERS)),
        1 => Term::Lit(rng.below(9) as Int - 4),
        2 => Term::Var(*rng.pick(&[0, 1, 2, Var::MAX - 1, Var::MAX])),
        3 => Term::BVar(*rng.pick(&[0, 0, 1, u32::MAX])),
        4 => Term::Len(sub(rng)),
        5 | 6 => Term::Sel(sub(rng), sub(rng)),
        7 => Term::Upd(sub(rng), sub(rng), sub(rng)),
        _ => Term::Bin(rng.pick(&Op::ALL).0, sub(rng), sub(rng)),
    }
}

fn garbage_form(rng: &mut Rng, depth: u32) -> Form {
    let sub = |rng: &mut Rng| Box::new(garbage_form(rng, depth.saturating_sub(1)));
    let (a, b) = (garbage_term(rng, 2), garbage_term(rng, 2));
    match rng.below(if depth == 0 { 6 } else { 12 }) {
        0..=2 => Form::Cmp(rng.pick(&Cmp::ALL).0, a, b),
        3 if rng.below(2) == 0 => Form::Perm((0..rng.below(3)).map(|_| a.clone()).collect(), vec![b]),
        3 => Form::AEq(a, b),
        4 => Form::HasTy(a, Ty::Int(Int::MIN, Int::MAX)),
        5 => Form::HasTy(a, Ty::Arr(-5, Int::MAX)),
        6 | 7 => Form::Not(sub(rng)),
        8 => Form::And(sub(rng), sub(rng)),
        9 => Form::Or(sub(rng), sub(rng)),
        10 => Form::Imp(sub(rng), sub(rng)),
        _ => Form::All(a, b, sub(rng)),
    }
}

#[test]
fn garbage_does_not_panic() {
    let count = std::env::var("GARBAGE").map_or(5000, |n| n.parse().unwrap());
    let mut rng = Rng(6);
    let mut seen = [0; 4];
    for _ in 0..count {
        let hyps = (0..rng.below(5)).map(|_| garbage_form(&mut rng, 3)).collect();
        let goal = garbage_form(&mut rng, 2);
        let ob = Ob { func: 0, label: 0, kind: String::new(), hyps, goal, vars: vec![] };
        seen[match prove(&ob, &Limits { steps: 200_000 }) {
            Outcome::Proved(mut cert) => {
                perturb(&mut cert, &mut rng);
                check(&ob, &cert);
                3
            }
            Outcome::Failed { model, reason } => {
                assert!(reason != Reason::Saturated || model.is_some(), "own certificate rejected: {ob:?}");
                reason as usize
            }
        }] += 1;
    }
    println!("garbage: {seen:?} saturated, timeout, overflow, proved");
}

// ---- Against the checker in Lean ----

fn trothck(command: &str, files: &[&str]) -> Vec<Sexpr> {
    let built = concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/.lake/build/bin/trothck");
    let path = std::env::var_os("TROTHCK").unwrap_or(built.into());
    let dir = std::env::temp_dir().join(format!("troth-prover-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let files: Vec<_> = files.iter().enumerate().map(|(n, text)| (dir.join(n.to_string()), text)).collect();
    files.iter().for_each(|(path, text)| std::fs::write(path, text).unwrap());
    let out = std::process::Command::new(&path).arg(command).args(files.iter().map(|f| &f.0)).output();
    std::fs::remove_dir_all(&dir).unwrap();
    let out = out.unwrap_or_else(|e| {
        panic!("can't run {}: {e}; build it with `lake build` in formal/, or set TROTHCK", path.display())
    });
    let errors = String::from_utf8_lossy(&out.stderr);
    assert!(matches!(out.status.code(), Some(0 | 1)), "trothck {command}: {errors}");
    parse(&String::from_utf8(out.stdout).unwrap()).unwrap()
}

/// The same value with the factors of products in another order, or multiplied out in part.
fn rearrange(t: &Term, rng: &mut Rng) -> Term {
    let Term::Bin(op, a, b) = t else { return t.clone() };
    let (a, b) = (rearrange(a, rng), rearrange(b, rng));
    let bin = |op, a: &Term, b: &Term| Term::Bin(op, Box::new(a.clone()), Box::new(b.clone()));
    match (op, rng.below(4), &a, &b) {
        (Op::Mul, 0, Term::Bin(Op::Mul, c, d), _) => bin(Op::Mul, c, &bin(Op::Mul, d, &b)),
        (Op::Mul, 1, Term::Bin(o @ (Op::Add | Op::Sub), c, d), _) => {
            bin(*o, &bin(Op::Mul, c, &b), &bin(Op::Mul, d, &b))
        }
        (Op::Mul, 0..3, ..) => bin(Op::Mul, &b, &a),
        _ => bin(*op, &a, &b),
    }
}

/// Goals `t <= u`, which one multiplier proves if both sides are the same when multiplied out.
fn equal_products(rng: &mut Rng) -> Vec<Ob> {
    let sum = |first: u32, n: u32| {
        (1..n).fold(format!("(var {first})"), |t, x| format!("(add {t} (var {}))", first + x))
    };
    let (s, t) = (sum(0, 8), sum(10, 9));
    let mul = |a: &str, b: &str| format!("(mul {a} {b})");
    let (z, len, len_upd) = ("(var 20)", "(len (var 21))", "(len (upd (var 21) 0 1))");
    let large = mul(&s, &t);
    let mut pairs = vec![
        // 64 products, the same with a constant, 72, and 72 of which 8 cancel first.
        (mul(&s, &sum(10, 8)), mul(&sum(10, 8), &s)),
        (mul(&format!("(add {s} 5)"), &sum(10, 8)), mul(&sum(10, 8), &format!("(add 5 {s})"))),
        (large.clone(), mul(&t, &s)),
        (large.clone(), large.clone()),
        (mul(&s, &format!("(sub {t} (var 18))")), mul(&sum(10, 8), &s)),
        // The factors of what isn't multiplied out stay as they are written.
        (mul(&large, z), mul(z, &large)),
        (mul(&large, z), mul(&mul(z, &t), &s)),
        (mul(&large, &mul(z, z)), mul(z, &mul(&large, z))),
        (mul(&mul(&s, &mul("2", &t)), z), mul(z, &mul(&s, &mul(&t, "2")))),
        (mul(&mul(&s, &mul("2", &t)), z), mul("2", &mul(z, &large))),
        (mul(&large, len), mul(len_upd, &large)),
        (mul(&mul(&s, &mul(&t, len)), z), mul(&mul(&large, z), len)),
        (mul(&mul(&s, &mul(&t, len_upd)), z), mul(&mul(&large, z), len)),
        (mul("0", &large), "0".into()),
        (mul(&large, "(sub (var 0) (var 0))"), "0".into()),
        (
            mul("(add (var 0) (var 1))", "(sub (var 0) (var 1))"),
            "(sub (mul (var 0) (var 0)) (mul (var 1) (var 1)))".into(),
        ),
    ];
    let mut random = Gen { rng: Rng(8), kind: Kind::Products };
    for n in 0..300 {
        let mut factor =
            || if n % 2 == 0 { random.term(3, 0) } else { sum(rng.below(4) as u32, 6 + rng.below(5) as u32) };
        let text = mul(&mul(&factor(), &factor()), &factor());
        let form = Ob::read(&parse(&format!("(ob 0 0 p () (le {text} 0) ())")).unwrap()[0]).unwrap().goal;
        let Form::Cmp(_, t, _) = form else { unreachable!() };
        let same = (0..3).fold(t, |t, _| rearrange(&t, rng));
        pairs.push((text, same.to_string()));
    }
    pairs
        .iter()
        .flat_map(|(t, u)| [ob("", &format!("(le {t} {u})")), ob("", &format!("(le {u} {t})"))])
        .collect()
}

/// The search has other ways to prove this. Fact 2 is the negated goal.
fn proof_with_aeqtrans() -> (Ob, Cert) {
    let ob = ob("(aeq (var 0) (var 1)) (aeq (var 2) (var 1))", "(aeq (var 0) (var 2))");
    let premises = Cert::Cases(4, Box::new(Cert::Contra(5, 0)), Box::new(Cert::Contra(5, 1)));
    let use_it = Cert::Cases(3, Box::new(premises), Box::new(Cert::Contra(2, 4)));
    let [a, b, c] = [0, 1, 2].map(Term::Var);
    (ob, Cert::Lem(Lemma::AEqTrans(a, b, c), Box::new(use_it)))
}

#[test]
fn agrees_with_trothck() {
    let mut rng = Rng(7);
    let products = equal_products(&mut rng);
    let table = valid().into_iter().chain(invalid()).map(|(_, ob)| ob);
    let (by_hand, aeqtrans) = proof_with_aeqtrans();
    let mut obs: Vec<Ob> = products.iter().cloned().chain([by_hand]).chain(table).collect();
    for kind in [Kind::Linear, Kind::Products, Kind::Arrays, Kind::Perms, Kind::Tables] {
        obs.extend(fuzz(9, 300, kind).1.into_iter().map(|(ob, _)| ob));
    }
    // Each is followed by one that is slightly different.
    let obs: Vec<Ob> =
        obs.into_iter().flat_map(|ob| [perturb_ob(&ob, &mut rng), ob].into_iter().rev()).collect();
    let mut cases = vec![];
    for (n, pair) in obs.chunks(2).enumerate() {
        let cert = if n < products.len() {
            Cert::Lin(vec![(pair[0].hyps.len() as u32, 1)])
        } else if n == products.len() {
            assert!(check(&pair[0], &aeqtrans));
            aeqtrans.clone()
        } else if let Outcome::Proved(cert) = prove(&pair[0], &Limits::default()) {
            cert
        } else {
            continue;
        };
        for k in 0..if n < products.len() { 1 } else { 6 } {
            let mut cert = cert.clone();
            (0..k / 2).for_each(|_| perturb(&mut cert, &mut rng));
            cases.push((&pair[k % 2], cert));
        }
    }
    let certs: String = cases.iter().map(|(_, cert)| format!("\n{cert}")).collect();
    for lemma in [
        "selupd",
        "div",
        "congsel",
        "congarr",
        "mulmono",
        "mulcong",
        "aeqrefl",
        "divvar",
        "selout",
        "aeqtrans",
        "aeqext",
        "permeq",
        "permtrans",
        "permlen",
        "permswap",
        "permindex",
    ] {
        assert!(certs.contains(&format!("(lem ({lemma} ")), "no certificate uses {lemma}");
    }
    let text = |ob: &Ob| {
        let hyps: Vec<String> = ob.hyps.iter().map(Form::to_string).collect();
        format!("(ob 0 0 test ({}) {} ())\n", hyps.join(" "), ob.goal)
    };
    let obs: String = cases.iter().map(|(ob, _)| text(ob)).collect();
    let verdicts = trothck("refute", &[&obs, &format!("(certs {certs})")]);
    assert_eq!(verdicts.len(), cases.len());
    let mut accepted = 0;
    for (verdict, (ob, cert)) in verdicts.iter().zip(&cases) {
        let lean = verdict.to_string().ends_with(" ok)");
        assert_eq!(check(ob, cert), lean, "{ob:?}\n{cert}\n{verdict}");
        accepted += usize::from(lean);
    }
    println!("{} certificates, of which both checkers accept the same {accepted}", cases.len());
}
