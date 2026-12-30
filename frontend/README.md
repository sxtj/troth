# The front end of Troth, in Troth

A test of the language, and a second opinion on the front end in Rust, which the compiler uses. It isn't part of the compiler.
[The design](../docs/design/FRONT_END_IN_TROTH.md) says why.

| Program | What is proved, besides that it returns and has no fault |
|---|---|
| [lexer.troth](lexer.troth) | The tokens cover the text without gaps. Each is what its kind says, a word is a keyword only if it is spelled like one, and none but white space could be longer. It stops only at the end, or where there is an error of the kind that it names. Not proved: which numbers are malformed or too large |
| [parser.troth](parser.troth) | The tree below the last node derives the whole text by the rules in the file: each node is one of the forms that its operator allows, its parts are earlier nodes, its tokens are those of its parts and the ones that the rule names, and operators bind as they should. The position of an error is one of a token. Not proved: that a text which it refuses has no tree, and which error it is. The rules don't say that a struct literal can't start in a condition, how high a tree may be, or that there are no nodes outside of the tree |

[A test](../crates/troth/tests/frontend.rs) compares them with the Rust on every program in the repository and on random ones, each also with
small changes. The parser gets the kinds of the tokens from the lexer, without white space and comments, and with a 0 at the end.

The functions of the parser that read something don't say what they make. In the end, `main` checks every node against the rules, and the
contract is what this check found. That is much less to prove, and says the same about the result. A tree that doesn't pass would be error 9,
which the test never saw.

Whoever wrote these programs had read the Rust before, so the two aren't independent. A [review](../research/reviews/parser/README.md) compared both with 641 texts written from
LANGUAGE_SPEC.md alone, and tried to find wrong trees that the contract allows.
