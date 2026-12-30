# 16. Input and output: a step function in a loop

**Decision.** A program with input and output has two functions, found by their names:

```troth
fn start() -> S
fn step(s: S, input: [u8]) -> (S, [u8])
```

`S` is any type. `step` gets the state and what was read, and returns the next state and what to write. An empty `input` is the end of the input.
It comes exactly once, and after that call the program ends. `troth serve FILE` runs the loop in the Lean semantics, and `troth build` makes a native
program of it if there is no `main`.

**Why.** Functions stay functions, so neither the semantics nor any proof about programs changed. `Src.serve` in `Serve.lean` is this loop over a
list of inputs. `serve_sound` says that the contract of `step` allows every output, call by call, and `serve_exact` that each call gets the state of the one before ([SOUNDNESS.md](../../SOUNDNESS.md)).
[EFFECTS.md](../design/EFFECTS.md) compares it with capabilities and with a trace in the semantics, which can come later.

**How.**

- `trothck serve` is a command of its own, so `trothck check` didn't grow. It evaluates `Src.Prog.check` on the tree that it runs, before it reads anything,
  and looks at the types of `start` and `step`. Then it calls `Src.serveOne` for each chunk, which evaluates `requires` first. If that is false, the
  program stops with exit code 1, and `step` isn't called.
- `troth` reads the input and passes on what one `read` gives, up to 1,024 bytes, so an answer can come before the next question. A native program takes up
  to 64 kB. **No contract can say how the input is cut**, and a program must not rely on it.
- A `step` that isn't proved to return is refused, unless there is `--partial`. `troth build` prints `partial` and goes on, as for `main`.
- A native program can't evaluate `requires`. If `start` or `step` has one, `troth build` adds two functions to a copy of the tree, one that calls `step` after `start`
  and one that calls `step` after `step`, each with any input, and `trothck` has to accept that copy too. Otherwise the error is `step-requires`. `Src.linked_enough` says that
  `serve` on that copy never comes to a call where `requires` is false. That the program without the two functions does the same was read and not proved ([SOUNDNESS.md](../../SOUNDNESS.md)).
- Input or output that can't be used ends the program with exit code 2. What was closed before the program started doesn't count, because the library of Rust opens `/dev/null` for it.
- A limit on memory applies to `troth serve`, and none on time.

**Trusted in addition.** For `troth serve`: `serve` in `Main.lean`, about 50 lines, and the two functions in `checker.rs` that pass bytes on. For a native program: the loop that
`native.rs` prints, on top of what [decision 15](0015-native-code-through-rust.md) lists.

**Given up.** A program can't end before its input does, open a file, or choose its exit code. A claim about all outputs together holds only
if the state carries what it needs.

**Alternatives.** An `enum` of events and commands instead of bytes needs a trusted reader and printer for values. Bytes need none, and decoding them in Troth can be verified. A check of
`requires` in native code would need native code for formulas.

**Revisit** when a real program needs to end early or to do more than read and write.
