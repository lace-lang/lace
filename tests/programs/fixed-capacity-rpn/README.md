# Fixed-Capacity RPN Program

[`fixed-capacity-rpn.lace.md`](fixed-capacity-rpn.lace.md) is one canonical
literate Lace application, not a fixture-local copy of the RPN pipeline. It
assembles the previously proved tokenizer, evaluator, and formatter with
bounded input collection and complete POSIX output transport. Reading the
document from top to bottom follows its pure-core-first proof decomposition:

1. tokenize complete byte runs;
2. evaluate a fixed operand stack;
3. format one complete bounded response;
4. collect at most 256 input bytes with a distinct overflow probe; and
5. select and transport one result or diagnostic without recursive error
   reporting.

Runtime control enters through the effectful shell instead: collection supplies
one bounded input to the three pure phases, and response selection then invokes
transport. Separating presentation order from execution order keeps each pure
contract available before the document introduces the effects that consume it.

The component fixtures established by external planning remain the
smallest proofs of those pure phase contracts. The link fixtures named
`fixed-capacity-rpn-*` in
[`tests/fixtures/compiler/link`](../../fixtures/compiler/link) compile this
exact document instead of restating it. One uses the production POSIX provider
for the public application matrix; the other supplies deterministic host
operations that force exact-capacity, interruption, short-progress, and
provider-failure paths.

Keeping the executable source here makes authorship and reading order
independent of the test harness. The current compiler checks each explicit
source input as a separate program, so the application is intentionally one
literate document until the part-document and package work tracked by external tracker
the related implementation steps can assemble source documents semantically. Package-owned
environment profiles and native inputs remain described outside the source. The explicit
generic capacities and per-byte `Int`/`Int32` accounting can become less
ceremonial after later implementation steps, respectively, without changing this program's
bounded behavior.
