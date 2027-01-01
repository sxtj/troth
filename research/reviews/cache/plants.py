#!/usr/bin/env python3
"""Plants mistakes, one at a time, and says which tests notice. In the root of the repository, with TROTHCK set. Each run of the tests goes
through limit.py on its own. plants.py [NAME..]"""
import os, subprocess, sys, time

CACHE, VERIFY, SEXPR = "crates/troth/src/cache.rs", "crates/troth/src/verify.rs", "crates/core/src/sexpr.rs"
MAIN = "crates/troth/src/main.rs"
PLANTS = {
    # Soundness and verdicts
    "accepted-if-reused": (VERIFY, "let (verdicts, accepted) = checked?;", "let (verdicts, mut accepted) = checked?;\n    accepted |= reused > 20;"),
    "no-clear": (VERIFY, "        cache.refuse(refused);\n", ""),
    "retry-only-after-errors": (VERIFY, "if !refused.is_empty() {", "if !refused.is_empty() && checked.is_err() {"),
    "retry-only-after-rejected": (VERIFY, "if !refused.is_empty() {", "if !refused.is_empty() && checked.is_ok() {"),
    "add-without-verdict": (VERIFY, ".filter(|(c, _)| c.verdict == Verdict::Ok);\n    if let Err", ";\n    if let Err"),
    "write-error-is-an-error": (VERIFY, '        eprintln!("note: {e}");', "        return Err(e);"),
    "refused-lines-stay": (CACHE, ".filter(|line| !refused.contains(line))", ".filter(|line| !refused.contains(line) || true)"),
    "refuses-everything": (CACHE, ".filter(|line| !refused.contains(line))", ".filter(|line| !refused.contains(line) && refused.is_empty())"),
    "find-without-check": (CACHE, "troth_prover::check(ob, &cert).then(|| (cert, line.clone()))", "_ = ob;\n            Some((cert, line.clone()))"),
    # Mapping
    "fresh-off-by-one": (CACHE, "|x| x.saturating_add(1))", "|x| x.saturating_add(2))"),
    "fresh-of-entry-ignored": (CACHE, "Some(new) => fresh.checked_add(new),", "Some(_) => Some(fresh),"),
    "positions-off-by-one": (CACHE, "saturating_add(facts.len() as u32);", "saturating_add(facts.len() as u32 + 1);"),
    "elem-position-forgotten": (CACHE, " | Cert::Elem(i, _, c) => {\n                f(i);\n                c\n            }", " => {\n                f(i);\n                c\n            }\n            Cert::Elem(_, _, c) => c,"),
    "first-place": (CACHE, "fits.iter().find(|j| **j == self.places[i]).or(fits.first())", "fits.first()"),
    "only-the-old-place": (CACHE, "fits.iter().find(|j| **j == self.places[i]).or(fits.first())", "fits.iter().find(|j| **j == self.places[i])"),
    "unknown-variable": (CACHE, "None => Some(vars.get(&x).copied().unwrap_or(x)),", "None => vars.get(&x).copied(),"),
    "no-limit-on-nesting": (CACHE, "depth > MAX_NESTING", "depth > usize::MAX - 1"),
    "nesting-100": (CACHE, "const MAX_NESTING: usize = 2000;", "const MAX_NESTING: usize = 100;"),
    # The file
    "overwrites-notes": (CACHE, "bytes.is_empty() || bytes.starts_with(HEADER.as_bytes())", "true"),
    "unreadable-is-empty": (CACHE, "Err(e) if e.kind() == ErrorKind::NotFound => {}", "Err(e) if e.kind() != ErrorKind::Other => {}"),
    "opens-anything": (CACHE, "is_ok_and(|m| !m.is_file())", "is_ok_and(|m| !m.is_file() && false)"),
    "link-is-replaced": (CACHE, "let file = file.canonicalize().or_else(aim).unwrap_or(file);", "_ = aim(());"),
    "evidence-is-lost": (MAIN, "            .and_then(|_| Cache::from_env())\n", ""),
    "reads-everything": (CACHE, "f.take(MAX_SIZE as u64).read_to_end(&mut bytes)", "{ let mut f = f.take(u64::MAX); f.read_to_end(&mut bytes) }"),
    "no-limit-on-size": (CACHE, "if size > MAX_SIZE {", "if size > usize::MAX - 1 {"),
    "forgets-old-lines": (CACHE, "lines.into_iter().chain(old)", "{ _ = old; lines }"),
    "old-lines-first": (CACHE, "lines.into_iter().chain(old)", "old.chain(lines)"),
    "not-read-again": (CACHE, "self.lines = Cache::open(file.clone())?.lines;", "_ = file;"),
    "writes-in-place": (CACHE, 'new.push(format!(".{:x}", RandomState::new().hash_one(())));', ""),
    "same-name-for-all": (CACHE, 'new.push(format!(".{:x}", RandomState::new().hash_one(())));', 'new.push(".new");'),
    "early-link-is-replaced": (CACHE, ".or_else(aim)", ".or_else(|e| aim(()).and(Err(e)))"),
    "other-rights": (CACHE, "rights.map_or(Ok(()), |r| out.set_permissions(r))?;", "_ = rights;"),
    "read-only-is-replaced": (CACHE, "old => Some(old?.metadata()?.permissions()),", "_ => Some(std::fs::metadata(file)?.permissions()),"),
    "temporary-file-stays": (CACHE, "            _ = std::fs::remove_file(&new);\n", ""),
    "always-writes": (CACHE, "lines.iter().all(|line| old.contains(line)) {", "lines.iter().all(|line| old.contains(line)) && false {"),
    # Reading
    "swapped-cases": (SEXPR, '("cases", [i, c, d]) =>', '("cases", [i, d, c]) =>'),
    "swapped-permtrans": (SEXPR, '("permtrans", [a, b, c]) =>', '("permtrans", [a, c, b]) =>'),
    "no-elem": (SEXPR, '("elem", [i, t, c]) =>', '("elements", [i, t, c]) =>'),
}
TESTS = [["-p", "troth-core"], ["-p", "troth", "--test", "cache"], ["-p", "troth", "--test", "claims", "--test", "proofs"]]


def test(args, seconds=150):
    start = time.time()
    r = subprocess.run([sys.executable, "tools/limit.py", "--seconds", str(seconds), "4", "cargo", "test", "-q", *args], capture_output=True, text=True, errors="replace")
    failed = [l for l in r.stdout.splitlines() if l.startswith("    ") or "panicked" in l]
    if "error[" in r.stderr or "could not compile" in r.stderr:
        return "DOESN'T COMPILE " + r.stderr[-1500:], 0
    return (r.returncode != 0 and (f"exit {r.returncode}: " + "; ".join(sorted({f.strip() for f in failed if f.startswith('    ')}))[:160])), time.time() - start


names = sys.argv[1:] or list(PLANTS)
if names == ["none"]:
    for args in TESTS:
        print(args, *test(args, 300), flush=True)
    sys.exit()
for name in names:
    file, old, new = PLANTS[name]
    # `claims` and `proofs` have no file, and `core` has no cache.
    about_files = list(PLANTS).index("overwrites-notes") <= list(PLANTS).index(name) <= list(PLANTS).index("always-writes")
    text = open(file).read()
    assert text.count(old) == 1, (name, text.count(old))
    try:
        open(file, "w").write(text.replace(old, new))
        for args in TESTS[1:2] if about_files else TESTS:
            noticed, seconds = test(args)
            if noticed:
                print(f"{name}: noticed by {args[-1]} ({seconds:.0f} s): {noticed}", flush=True)
                break
        else:
            print(f"{name}: NOBODY NOTICES", flush=True)
    finally:
        open(file, "w").write(text)
