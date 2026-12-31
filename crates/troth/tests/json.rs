//! The JSON parser in examples/json, one program in five files. No other test takes them, because none of them is a program alone.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Arc;
use troth::checker::{Checker, certs_text};
use troth::diag::Sources;
use troth::interp::{self, Outcome, Value};
use troth::{Compiled, compile_files, native, verify};
use troth_core::source;

/// JSON texts by RFC 8259, and the same without white space.
const YES: [(&[u8], &[u8]); 62] = [
    // `ws`, `value`
    (b"null", b"null"),
    (b" \t\r\n true\n\r\t ", b"true"),
    (b"false ", b"false"),
    // `number`
    (b"0", b"0"),
    (b"-0", b"-0"),
    (b"9", b"9"),
    (b"-10", b"-10"),
    (b"1234567890", b"1234567890"),
    (b"0.0", b"0.0"),
    (b"-1.50", b"-1.50"),
    (b"10.01", b"10.01"),
    (b"0e0", b"0e0"),
    (b"1E9", b"1E9"),
    (b"1e+09", b"1e+09"),
    (b"1e-00", b"1e-00"),
    (b"-0.5E-7", b"-0.5E-7"),
    (b"123456789012345678901234567890e999999", b"123456789012345678901234567890e999999"),
    // `string`
    (b"\"\"", b"\"\""),
    (b"\" [ , ] \"", b"\" [ , ] \""),
    (br#""\"\\\/\b\f\n\r\t""#, br#""\"\\\/\b\f\n\r\t""#),
    (br#""\u0000\uabcd\uEF09""#, br#""\u0000\uabcd\uEF09""#),
    (br#""\\u""#, br#""\\u""#),
    // Half of a pair, which section 8.2 allows, and the other way round
    (br#""\ud800""#, br#""\ud800""#),
    (br#""\uDC00\uD800""#, br#""\uDC00\uD800""#),
    (b"\"\x7f\"", b"\"\x7f\""),
    (b"\"!#[]~\"", b"\"!#[]~\""),
    // The first and the last code point of each size, and those next to the surrogates
    (b"\"\xc2\x80\xdf\xbf\"", b"\"\xc2\x80\xdf\xbf\""),
    (b"\"\xe0\xa0\x80\xef\xbf\xbf\"", b"\"\xe0\xa0\x80\xef\xbf\xbf\""),
    (b"\"\xed\x9f\xbf\xee\x80\x80\"", b"\"\xed\x9f\xbf\xee\x80\x80\""),
    (b"\"\xf0\x90\x80\x80\xf4\x8f\xbf\xbf\"", b"\"\xf0\x90\x80\x80\xf4\x8f\xbf\xbf\""),
    (
        b"\"\xe1\x80\x80\xec\xbf\xbf\xf1\x80\x80\x80\xf3\xbf\xbf\xbf\"",
        b"\"\xe1\x80\x80\xec\xbf\xbf\xf1\x80\x80\x80\xf3\xbf\xbf\xbf\"",
    ),
    (b"\"\xef\xbb\xbf\"", b"\"\xef\xbb\xbf\""),
    // `array`
    (b"[]", b"[]"),
    (b" [ ] ", b"[]"),
    (b"[1]", b"[1]"),
    (b"[ 1 , 2 ]", b"[1,2]"),
    (b"[[],[[]],{}]", b"[[],[[]],{}]"),
    (b"[null,true,false,\"\",0,[],{}]", b"[null,true,false,\"\",0,[],{}]"),
    (b"[-1\t]", b"[-1]"),
    (b"[\"a\",\"b\"]", b"[\"a\",\"b\"]"),
    // `object`
    (b"{}", b"{}"),
    (b"\n{\n}\n", b"{}"),
    (b"{\"\":0}", b"{\"\":0}"),
    (b"{ \"a\" : \"b\" , \"c\" : \"d\" }", b"{\"a\":\"b\",\"c\":\"d\"}"),
    (b"{\"a\":1,\"a\":1}", b"{\"a\":1,\"a\":1}"),
    (b"{\"a\":{\"b\":[{}]},\"c\":[\"d\",{\"e\":null}]}", b"{\"a\":{\"b\":[{}]},\"c\":[\"d\",{\"e\":null}]}"),
    (b"{\"\\u0061\":[]}", b"{\"\\u0061\":[]}"),
    // A value after a bracket is closed goes on with the bracket around it.
    (b"[{\"a\":[1]},\"b\"]", b"[{\"a\":[1]},\"b\"]"),
    (b"{\"a\":[],\"b\":{}}", b"{\"a\":[],\"b\":{}}"),
    (b"[[1],2]", b"[[1],2]"),
    (b"{\"a\":{},\"b\":2}", b"{\"a\":{},\"b\":2}"),
    (b"[{},{}]", b"[{},{}]"),
    // Next to a token without white space
    (b"[1,true,\"\",null]", b"[1,true,\"\",null]"),
    (b"[1.0,1e1,1]", b"[1.0,1e1,1]"),
    (b"{\"a\":1}", b"{\"a\":1}"),
    (b"{\"a\":1.5}", b"{\"a\":1.5}"),
    (b"{\"a\":1e5}", b"{\"a\":1e5}"),
    (b"{\"a\":true}", b"{\"a\":true}"),
    (b"\r1", b"1"),
    (b"\t1", b"1"),
    (b"\n1", b"1"),
    (b" 1", b"1"),
];

/// Texts that are none, and where that shows: the token or the character of a string that can't stand there, or the first byte that can't belong to a number
/// or a word, or the end.
const NO: [(&[u8], usize); 116] = [
    // `value` and `ws`
    (b"", 0),
    (b" \n", 2),
    (b"nul", 3),
    (b"nulll", 4),
    (b"nUll", 1),
    (b"True", 0),
    (b"truefalse", 4),
    (b"\x0b1", 0),
    (b"\x0c1", 0),
    (b"\xc2\xa01", 0),
    (b"1 2", 2),
    (b"NaN", 0),
    (b"-Infinity", 1),
    (b"'a'", 0),
    (b"// a\n1", 0),
    // A byte order mark
    (b"\xef\xbb\xbf1", 0),
    // `number`
    (b"01", 1),
    (b"-01", 2),
    (b"-", 1),
    (b"- 1", 1),
    (b"+1", 0),
    (b".5", 0),
    (b"1.", 2),
    (b"1.e5", 2),
    (b"1.5.5", 3),
    (b"1e", 2),
    (b"1e+", 3),
    (b"1e+-1", 3),
    (b"1e5e5", 3),
    (b"1e5.5", 3),
    (b"0x1", 1),
    (b"1a", 1),
    (b"1_0", 1),
    (b"--1", 1),
    (b"-a", 1),
    // `string`
    (b"\"", 1),
    (b"\"a", 2),
    (b"a\"", 0),
    (b"\"\n\"", 1),
    (b"\"\x1f\"", 1),
    (b"\"\x00\"", 1),
    (b"\"\\x\"", 1),
    (b"\"\\\"", 3),
    (b"\"\\u12\"", 1),
    (b"\"\\u00g0\"", 1),
    (b"\"\\u000", 1),
    (b"\"\\U0000\"", 1),
    (b"\"a\"b\"", 3),
    (b"\"\"\"\"", 2),
    (b"\"ab\\", 3),
    // What isn't UTF-8: alone, too long, half of a pair, too large, cut off
    (b"\"\x80\"", 1),
    (b"\"\xc1\xbf\"", 1),
    (b"\"\xc2\"", 1),
    (b"\"\xc2\xc0\"", 1),
    (b"\"\xe0\x9f\xbf\"", 1),
    (b"\"\xe1\x80\"", 1),
    (b"\"\xed\xa0\x80\"", 1),
    (b"\"\xf0\x8f\xbf\xbf\"", 1),
    (b"\"\xf4\x90\x80\x80\"", 1),
    (b"\"\xf5\x80\x80\x80\"", 1),
    (b"\"\xf1\x80\x80\"", 1),
    (b"\"\xff\"", 1),
    (b"\"\xc3", 1),
    (b"\xff", 0),
    // `array`
    (b"[", 1),
    (b"]", 0),
    (b"[1", 2),
    (b"[1,", 3),
    (b"[1,]", 3),
    (b"[,1]", 1),
    (b"[,]", 1),
    (b"[1,,2]", 3),
    (b"[1 2]", 3),
    (b"[1}", 2),
    (b"[1]]", 3),
    (b"[]1", 2),
    (b"[][]", 2),
    (b"[1:2]", 2),
    (b"[true false]", 6),
    (b"[\"a\":1]", 4),
    (b"[[],[1 2]]", 7),
    // A token that can't stand there and is broken too is named where it breaks.
    (b"[1 \"abc", 7),
    (b"[1 tru]", 6),
    (b"{\"a\" -}", 6),
    // `object`
    (b"{", 1),
    (b"}", 0),
    (b"{\"a\"", 4),
    (b"{\"a\":", 5),
    (b"{\"a\":1", 6),
    (b"{\"a\":1,", 7),
    (b"{\"a\"}", 4),
    (b"{\"a\":}", 5),
    (b"{\"a\":1,}", 7),
    (b"{,}", 1),
    (b"{\"a\",1}", 4),
    (b"{\"a\" 1}", 5),
    (b"{\"a\"::1}", 5),
    (b"{\"a\":1 \"b\":2}", 7),
    (b"{1:2}", 1),
    (b"{a:1}", 1),
    (b"{null:1}", 1),
    (b"{\"a\":\"b\":1}", 8),
    (b"{\"a\":1]", 6),
    (b"{\"a\":1}}", 7),
    (b"{\"a\":1,2}", 7),
    (b"{[]:1}", 1),
    (b"[{]}", 2),
    (b"[{\"a\":1],2}", 7),
    (b"{\"a\":[1}", 7),
    (b"[{\"a\":1},\"b\":2]", 12),
    (b"{\"a\":[],2}", 8),
    (b"{\"a\":{\"b\":1},[]:1}", 13),
    (b",", 0),
    (b":", 0),
    (b"\"a\":1", 3),
    (b"1,2", 1),
];

fn answer(text: &[u8]) -> Vec<u8> {
    if let Some((_, out)) = YES.iter().find(|(yes, _)| *yes == text) {
        return [out, &b"\n"[..]].concat();
    }
    let (_, at) = NO.iter().find(|(no, _)| *no == text).unwrap();
    format!("not JSON: byte {at}\n").into_bytes()
}

fn texts() -> impl Iterator<Item = &'static [u8]> {
    YES.iter().map(|(text, _)| *text).chain(NO.iter().map(|(text, _)| *text))
}

fn program(change: impl Fn(String) -> String) -> Compiled {
    let files = ["grammar", "tokens", "parse", "minify", "exact"].map(|name| {
        let path = format!("{}/../../examples/json/{name}.troth", env!("CARGO_MANIFEST_DIR"));
        (format!("{name}.troth"), change(std::fs::read_to_string(path).unwrap()))
    });
    compile_files(&Sources::new(files.to_vec())).unwrap_or_else(|d| panic!("{d:?}"))
}

struct Folder(PathBuf);

impl Drop for Folder {
    fn drop(&mut self) {
        std::fs::remove_dir_all(&self.0).unwrap();
    }
}

fn output(program: &Path, args: &[PathBuf], input: &[u8]) -> Vec<u8> {
    let mut command = Command::new(program);
    let mut child = command.args(args).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    let (mut stdin, input) = (child.stdin.take().unwrap(), input.to_vec());
    let writer = std::thread::spawn(move || stdin.write_all(&input));
    let out = child.wait_with_output().unwrap();
    writer.join().unwrap().unwrap();
    assert!(out.status.success());
    out.stdout
}

/// All five files together are verified, always return and copy no array, and the native program gives the answers above.
/// One test for all of it, because the proof takes most of the time.
#[test]
fn verifies_and_answers() {
    let checker = Checker::find().unwrap();
    let c = program(|text| text);
    let report = verify::prove(&c.tree, &checker, &Default::default()).unwrap();
    assert!(report.accepted, "{} unproved", report.obs.iter().filter(|o| o.reason.is_some()).count());
    assert!((0..c.tree.len()).all(|i| c.is_total(i)));

    let dir = Folder(std::env::temp_dir().join(format!("troth-json-{}", std::process::id())));
    std::fs::create_dir(&dir.0).unwrap();
    let exe = dir.0.join("minify");
    let entry = native::entry(&c.program).ok().flatten().unwrap();
    // `main` would run instead, and the claims are about these two.
    assert!(matches!(entry, native::Entry::Loop(..)));
    let (text, copies) = native::rust(&c, entry, &checker).unwrap();
    assert!(copies.is_empty(), "{copies:?}");
    native::compile(&text, &["-O"], checker.limits, &exe).unwrap();
    let native = |input: &[u8]| output(&exe, &[], input);
    for text in texts() {
        assert_eq!(native(text), answer(text), "{:?}", String::from_utf8_lossy(text));
    }

    // Nothing is recursive, so there is an answer for any depth.
    let n = 100_000;
    let deep = "[".repeat(n) + &"]".repeat(n);
    assert!(native(deep.as_bytes()) == (deep.clone() + "\n").as_bytes());
    assert_eq!(native(&deep.as_bytes()[..n]), format!("not JSON: byte {n}\n").as_bytes());
    assert_eq!(native((deep + "]").as_bytes()), format!("not JSON: byte {}\n", 2 * n).as_bytes());
    assert_eq!(native(&[b' '; 1_234_567]), b"not JSON: byte 1234567\n");
    // Longer than the pieces that a program reads
    let long = format!("[{}1]", "{\"a\" : [\"\u{e9}\\n\", -1.5e3]},\n".repeat(20_000));
    let short = long.replace(" : ", ":").replace(", ", ",").replace(",\n", ",") + "\n";
    assert!(native(long.as_bytes()) == short.as_bytes());

    // In the Lean semantics, in pieces of one byte. `trothck` reads how many bytes come, and the bytes. No bytes are the end.
    let mut args = vec![PathBuf::from("serve")];
    for (name, text) in [("tree", source::program(&c.tree)), ("certs", certs_text(&report.certs))] {
        args.push(dir.0.join(name));
        std::fs::write(args.last().unwrap(), text).unwrap();
    }
    let text = b" { \"a\\n\xc3\xa9\" : [ true , -1.5e+3 ] } ";
    for (text, out) in
        [(&text[..], &b"{\"a\\n\xc3\xa9\":[true,-1.5e+3]}\n"[..]), (b"[1, 2,]", b"not JSON: byte 6\n")]
    {
        let pieces: Vec<u8> = text.iter().flat_map(|b| [b'1', b'\n', *b]).chain(*b"0\n").collect();
        assert_eq!(output(&checker.path, &args, &pieces), out);
    }
}

/// Runs a function, and checks all contracts and invariants on the way.
fn run(c: &Compiled, name: &str, args: Vec<Value>, fuel: u64) -> interp::Run {
    let f = c.program.fns.iter().position(|f| f.name == name).unwrap();
    interp::run(&c.program, f, args, fuel, true)
}

fn call(c: &Compiled, name: &str, args: Vec<Value>) -> (interp::Run, Vec<Value>) {
    let run = run(c, name, args, 100_000_000);
    let Outcome::Done(value, _) = &run.outcome else { panic!("{name}: {:?}", run.outcome) };
    let parts = if let Value::Tuple(parts) = value { parts.clone() } else { vec![value.clone()] };
    (run, parts)
}

fn bytes(text: &[u8]) -> Value {
    Value::Arr(Arc::new(text.iter().map(|b| Value::Int((*b).into())).collect()))
}

fn ints(values: impl IntoIterator<Item = usize>) -> Value {
    Value::Arr(Arc::new(values.into_iter().map(|n| Value::Int(n as i128)).collect()))
}

/// The two claims are true for each of the texts above, in pieces of one byte. The second one is about all that are JSON, and about none
/// of the others with the tokens that `parse` finds.
#[test]
fn the_claims_are_about_these_texts() {
    let c = program(|text| text);
    for text in texts() {
        let cuts = ints(0..=text.len());
        let (run_only, results) = call(&c, "only_json", vec![bytes(text), cuts.clone()]);
        let holds = |run: &interp::Run| {
            run.requires == Ok(true)
                && !run.requires_outside
                && run.ensures == Some(Ok(true))
                && run.violations.is_empty()
        };
        assert!(holds(&run_only), "{:?}", String::from_utf8_lossy(text));
        assert_eq!(format!("{:?}", results[1]), format!("{:?}", bytes(&answer(text))));

        let json = call(&c, "parse", vec![bytes(text)]).1.remove(1);
        let args = vec![bytes(text), json, cuts];
        if NO.iter().any(|(no, _)| *no == text) {
            // If `requires` is false, a proof may go on forever.
            let requires = run(&c, "every_json", args, 1_000_000).requires;
            assert_eq!(requires, Ok(false), "{:?}", String::from_utf8_lossy(text));
        } else {
            let (run, results) = call(&c, "every_json", args);
            assert!(holds(&run), "{:?}", String::from_utf8_lossy(text));
            assert_eq!(format!("{:?}", results[1]), format!("{:?}", bytes(&answer(text))));
        }
    }
}

/// A specification that says something else, or a claim that says less, is still proved if the program fits, so nothing else would notice it. Whoever
/// changes one of the two has to read it again, and put the new hash here.
#[test]
fn what_has_to_be_read_is_the_same() {
    let grammar = include_str!("../../../examples/json/grammar.troth");
    let exact = include_str!("../../../examples/json/exact.troth");
    let (_, claims) = exact.split_once("\n// The two claims, ").unwrap();
    assert!(claims.contains("\nfn only_json(") && claims.contains("\nfn every_json("));
    let hash = |text: &str| troth::sha256::hex(text.as_bytes());
    assert_eq!(hash(grammar), "893e6390d40cffb6a97423f55ae0ba5c71a843422f6ecd8e0bcdca5669391b90");
    assert_eq!(hash(claims), "47bdf660b600de27faf9b063d7454c3674a821bb012dbd8c024236d330abf689");
}

/// What comes after a text that is too long doesn't make it shorter.
#[test]
fn too_long() {
    let c = program(|text| text.replace("LONGEST: u64 = 1_000_000_000_000", "LONGEST: u64 = 4"));
    let long = b"too long\n";
    let cases: [(&[u8], &[usize], &[u8]); 5] = [
        (b"[12]", &[0, 2, 4], b"[12]\n"),
        (b"[123]", &[0, 2, 5], long),
        (b"[1,2,]", &[0, 2, 5, 6], long),
        (b"12345", &[0, 5], long),
        (b"1234511", &[0, 5, 6, 7], long),
    ];
    for (text, cuts, out) in cases {
        let (run, results) = call(&c, "only_json", vec![bytes(text), ints(cuts.iter().copied())]);
        assert!(run.requires == Ok(true) && run.ensures == Some(Ok(true)) && run.violations.is_empty());
        assert_eq!(format!("{:?}", results[1]), format!("{:?}", bytes(out)), "{cuts:?}");
    }
}
