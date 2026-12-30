# Bugs planted in the front end in Troth

`planted.py` puts one bug at a time into a copy of `frontend/lexer.troth` or `frontend/parser.troth`, and runs the comparison with the
front end in Rust (`crates/troth/tests/frontend.rs`, with fewer random programs than usual) and `troth prove`. By the author of both
programs, on 2026-12-30. This isn't a review.

| Program | Bug | Noticed by the comparison | By the proof |
|---|---|---|---|
| parser | operators group to the right | yes | no |
| parser | `+` binds as tightly as `*` | yes | yes |
| parser | a chained comparison is accepted | yes | no |
| parser | `==>` groups to the left | yes | no |
| parser | `{` after a name in a condition starts a struct | yes | no |
| parser | one level less is allowed | yes | no |
| parser | a level isn't counted on the way back | yes | no |
| parser | the higher sibling is forgotten | yes | no |
| parser | `-true` is a constant | yes | no |
| parser | `(T,)` is a type | yes | no |
| parser | `(a,)` is a tuple | yes | no |
| parser | `mut x: &mut T` is accepted | yes | no |
| parser | a method's error is at the dot | yes | no |
| parser | `permutation` takes any number | yes | no |
| parser | an `if` before `}` is a statement | yes | no |
| parser | an arm with a block needs a comma | yes | no |
| parser | `decreases` of a loop is forgotten | yes | no |
| parser | the parts of a sum are exchanged | yes | no |
| parser | check: `if` without looking at `else` | no | yes |
| parser | check: the last item may end anywhere | no | yes |
| parser | check: nodes from the second on | no | yes |
| parser | check: children where there are none | no | yes |
| parser | check: the last token can be anything | no | yes |
| parser | check: an arm never needs a comma | no | yes |
| parser | check: `if c { 1 } else { 2 } - 1` is one expression | no | yes |
| lexer | a number without digits is accepted | yes | no |
| lexer | the largest number is too large | yes | no |
| lexer | `final` is a name | yes | yes |

- **Each is noticed by one of the two.** The comparison sees the bugs that change the tree or the error of a text, and the proof the ones in the check that the
  contract relies on. While the parser is right, nothing that runs shows that its check is too weak. A [reviewer](../parser/README.md) found a bug that neither notices: a node
  that belongs to nothing, beside the right tree.
- **The proof of the parser says little about its reading functions, as intended.** With operators that group to the right it still verifies, because the check at the end
  turns the wrong tree into error 9. A bug that refuses a right program, or takes another way to read it that the rules allow too, is for the comparison alone.

```sh
cargo build --release
PYTHONDONTWRITEBYTECODE=1 python3 tools/limit.py --seconds 1800 4 python3 research/reviews/frontend/planted.py
```
