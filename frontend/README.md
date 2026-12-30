# The front end of Troth, in Troth

A test of the language, and a second opinion on the front end in Rust, which the compiler uses. It isn't part of the compiler.
[The design](../docs/design/FRONT_END_IN_TROTH.md) says why.

| Program | What is proved, besides that it returns and has no fault |
|---|---|
| [lexer.troth](lexer.troth) | The tokens cover the text without gaps. Each is what its kind says, a word is a keyword only if it is spelled like one, and none but white space could be longer. It stops only at the end, or where there is an error of the kind that it names. Not proved: which numbers are malformed or too large |

[A test](../crates/troth/tests/frontend.rs) compares them with the Rust on every program in the repository and on random ones, each also with
small changes. Whoever wrote these programs had read the Rust before, so the two aren't independent.
