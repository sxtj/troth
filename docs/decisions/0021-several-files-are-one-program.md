# 21. Several files are one program with one set of names

**Decision.** Every command that takes FILE takes several: `troth prove a.troth b.troth`. Together they are one program. Their order changes neither what the program means nor what verifies, every name can be used in every file, and a name that is defined twice is an error, wherever the two are. `trothck` gets one tree, as before. Nothing in `formal/`,
`crates/core` or `crates/prover` changed. [The design](../design/LARGER_LANGUAGE.md#1-several-files) has the reasons in full.

**Why.** Three proofs about the matching engine were in files of their own, and tests had to glue them behind its text. And a larger program is easier to read in parts.

**How.**

- **Which arguments are files.** The first one, whatever its name is, and after it every one up to the first that doesn't end in `.troth`. "Ends in" is the file name extension, in small or large letters, which is also how `troth build` finds out that it would overwrite a source file. A name that is only `.troth` has none, so it is still
  a possible name for a native program. A name of a source file anywhere else is a usage error, the value of an option, or an argument for `troth run` with a comment in it, see below.
- **One text.** The files are put behind each other, with a line break in between, and each one is parsed on its own. So half a function or a comment never goes on in the next file, and a position is still one number. The end of a file has a position that no other file has, because of the line break. Only `Sources` in `diag.rs` turns a
  position into a file, a line and a column.
- **Each file is read once.** A pipe has its text only once. With `--evidence`, `troth prove` read the files a second time, as it always had. For one file, that gave the error that the program has no functions. With a second file, the proof was about that one alone, and a wrong contract in the pipe passed. The reviewer found that.
- **What was read is listed.** The text output of `troth prove` has a line for each file, the JSON has `files`, and the manifest has `sources`, with the SHA-256 of each. For one file, all of this is as it was, with `file` and `source`. In JSON, each diagnostic and each obligation has a `file` if there are several.
- **The approved file stays one file**, and no part of the program ([decision 19](0019-approved-contracts-are-proved-again.md)).

**Trusted in addition.** That every file is read, and once, and that a message names the right place. A file that is missing can't make a false claim pass: `trothck` checks the program that is left. But then the answer is about less than somebody may think, and only the list shows it.

**Alternatives.** `use "text.troth";` in the program: then a program decides which files a tool opens. A namespace for each file: nothing here needs two functions with the same name. Checking a file alone: the theorem is about a whole program. All of these can come later, on top.

**Changed for one file.** The usage text. `troth prove /dev/stdin --evidence DIR` works. If two source files follow `troth build` and no name of a program, that is the error, also if the first one has errors of its own. And an argument for `troth run` can have a comment in it, as in `5//x.troth`, which is the number 5. Right after the source files, it is a file name now. After the name of a function, it is still 5.

**Costs.** Sample runs and counterexamples depend on the order of the files, as they do on the order of the functions in one. Messages join the names with ` + `, which a file name can have in it too. JSON and the manifest tell them apart. Two names in the list can look the same, for example with letters of another alphabet. `troth build a.troth .troth` still overwrites a file with that name. A mistake in the first file hides those in the others, because the parser stops at the first one, as before.

**Review.** [One](../../research/reviews/several_files/README.md), by an AI agent that had written none of it. It found the file that was read twice and five smaller things. Since then, an agent that had written none of it has read the whole change to `crates/troth/src` as it is now, and repeated the first finding on it. It found nothing wrong.

**Revisit** if two parts of a program need the same name for different things, or if a program gets so many files that nobody wants to list them.
