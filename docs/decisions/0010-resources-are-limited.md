# 10. Every heavy process has a limit and a supervisor

**Decision.** `troth` limits itself and `trothck` to 4 GB and 600 seconds, and a small watcher process stops `trothck`
if `troth` disappears. For development, `tools/limit.py` runs one heavy command at a time on the whole computer, with a
limit on memory and time, and writes a line for each run to a log.

**Why.** A stress test filled the memory of an 18 GB computer and took the desktop down. The search and the Lean checker
can both grow without a bound that the source text shows, and a killed parent used to leave its child running.

**How.** Both count what the system charges to a process, not only its resident memory. macOS compresses idle pages and
leaves them out of the resident size, so a limit on that alone would have come too late. `troth` starts `trothck` with a
watcher: a shell that waits for the end of a pipe, which closes however `troth` ends. No `unsafe` code and no
dependency was needed. `limit.py` has a guard process of its own, so that killing `limit.py` also ends its job.

A run that hits a limit is an error, never a verdict. `trothck` can only say yes by exiting with 0.

**Costs.** Memory is sampled, a few times per second, so a process can pass its limit for a moment. The watcher needs
`sh` and `ps`, so this part works on Unix only.

**Revisit** if Lean offers a memory limit for compiled programs that covers big integers, or if `troth` is meant to run
on Windows.
