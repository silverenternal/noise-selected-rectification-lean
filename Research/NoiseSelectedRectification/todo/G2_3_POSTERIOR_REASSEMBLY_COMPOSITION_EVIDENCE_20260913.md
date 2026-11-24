# G2-3 posterior reassembly composition evidence

`P2PosteriorReassemblyComposition.lean` was checked with
`lake env lean` after compiling its BL dependency. The theorem
`boundedLipschitzConverges_of_eventual_observable_reassembly` compiles and
`#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound`.

This is a conditional composition atom. It does not prove the missing
NSR-S physical allocation, chart limits, or complement decay needed to
instantiate the witness reassembly hypothesis.
