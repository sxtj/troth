# Review of enums and `match`

Commit reviewed: `558b6c4`. Run everything from the root of the repository, after `lake build` and `cargo build`, and
through `tools/limit.py`.

| File | What it does |
|---|---|
| `planted.py`, `patches/` | Plants one bug at a time and lists the tests that fail. The first line of a patch says what the bug is. |
| `before.txt` | What `planted.py` printed with the tests of the reviewed commit |
| `now.txt` | What it printed with the tests that this review added |
| `oracle.py` | Random programs, run by a second evaluator, by `troth run` and by `trothck run`, and claims of known truth for `troth prove` |
| `pairs.py` | Pairs of a true and a nearly true contract, and programs that must not compile |
| `Strong.lean` | Shows what the statement of `source_run` leaves out for enums, and proves it: `cd formal && lake env lean ../research/reviews/enums/Strong.lean` |

```sh
python3 tools/limit.py --seconds 180 9 python3 research/reviews/enums/planted.py patrot3 readinr
python3 tools/limit.py --seconds 180 4 python3 research/reviews/enums/oracle.py run 0 1000
python3 tools/limit.py --seconds 180 4 python3 research/reviews/enums/oracle.py prove 0 200
python3 tools/limit.py --seconds 180 4 python3 research/reviews/enums/pairs.py
```

All of `planted.py` takes longer than 180 s, so give it about eight names at a time. If a patch no longer applies, plant the bug
that its first line describes in the new code.
