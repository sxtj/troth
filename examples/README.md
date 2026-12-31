# Examples

All of these verify, and every function in them is proved to return. Times are in [BENCHMARKS.md](../BENCHMARKS.md).

| Program | What it shows | What is proved, besides no faults |
|---|---|---|
| [bounded.troth](bounded.troth) | Integers, conversions, overflow. **Start here** | `abs`, `min`, `max`, `clamp`, an average that can't overflow, an addition that stops at 255 |
| [array_ops.troth](array_ops.troth) | Loops, invariants, quantifiers, elements as `&mut` arguments | Fill, search, largest element, swap and reverse do what they say for every index |
| [binary_search.troth](binary_search.troth) | A `spec fn`, an early `return` | Finds the target if it is there, in a sorted array |
| [sort.troth](sort.troth) | `permutation` | Selection sort returns a sorted array with the same elements |
| [merge_sort.troth](merge_sort.troth) | A `permutation` of elements that go to another array | The same for a merge sort. An array that only the proof reads says where each element came from |
| [prefix_sums.troth](prefix_sums.troth) | Arrays of a computed length, sums that can't overflow | Every entry is the sum of the elements before it |
| [ledger.troth](ledger.troth) | Structs, calls | A transfer neither makes nor loses money, and leaves the other accounts alone |
| [orders.troth](orders.troth) | Enums and `match` | No money of an order gets lost, and only what was paid for is sent. Also finds the first smallest element |
| [buffer.troth](buffer.troth) | `&mut` parameters, `final(b)` | What is written to a buffer arrives, what was there stays, and it never holds more than fits |
| [ring_buffer.troth](ring_buffer.troth) | A struct with an invariant that all functions keep | A queue that wraps around returns its elements in order |

Larger programs are the [lexer and the parser of Troth, in Troth](../frontend/README.md), and four that read and write, three in [loops/](loops) and one in five files in [json/](json):

| Program | What it does | What is proved, besides no faults |
|---|---|---|
| [upper.troth](loops/upper.troth) | Makes small letters large | Every byte of the output |
| [count.troth](loops/count.troth) | Counts lines and bytes | The number of bytes |
| [matching.troth](loops/matching.troth) | A [matching engine](../docs/design/MATCHING_ENGINE.md): orders to buy and sell come in, and trades go out | What a line does to the book: the best price goes first and then the oldest order, nothing gets lost, nobody trades beyond their limit, and nobody waits who could trade. Which lines are orders, and what is written for each. Not that this happens for every line |
| [json/](json) | A [JSON parser](../docs/design/JSON.md): writes JSON without white space, or says that it is none | It accepts a text of up to 10^12 bytes exactly if its [specification of RFC 8259](json/grammar.troth) calls it JSON, and writes its tokens byte for byte. That the native program does the same is tested |

```sh
troth prove examples/sort.troth
troth run examples/binary_search.troth 5
troth run examples/array_ops.troth reverse '[1,2,3]'
```

A line such as `// run: main 5 => 2` at the top of a file is a test: `cargo test` runs `main` with 5 and expects 2.
