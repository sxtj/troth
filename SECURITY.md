# Security

Troth is a research prototype. Nothing should depend on it yet, there are no releases, and only the newest commit on
`main` gets fixes.

**A false contract that `troth prove` accepts** is the worst bug that we can have, but it isn't secret. Please open a
[soundness bug](https://github.com/sxtj/troth/issues/new?template=soundness.yml) in public.

**Something that harms people who only run the tool**, for example a source file that makes `troth` write, delete or run
something that it shouldn't: please [report it privately](https://github.com/sxtj/troth/security/advisories/new).

[THREAT_MODEL.md](THREAT_MODEL.md) says what we defend against. Using a lot of time or memory is a known
limitation and an ordinary bug.
