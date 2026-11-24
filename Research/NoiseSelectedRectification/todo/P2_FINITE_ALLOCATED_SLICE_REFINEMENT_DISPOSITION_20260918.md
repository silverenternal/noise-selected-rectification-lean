# P2 finite allocated-slice rectangle refinement disposition (2026-09-18)

`P2NSRSFiniteAllocatedSliceRectangleRefinement.lean` elaborates and its two
headline theorems replay with ordinary printed axioms. It is deliberately not
registered in the trusted boundary because its import chain includes
`P2NSRSNearLevelFrozenGramInterface.lean`, whose declarations depend on
`sorryAx`.

The finite refinement theorem is therefore retained as an untrusted candidate:
it may be revisited after replacing the frozen-Gram dependency with a
`sorryAx`-free interface. No G2-2 claim is based on this file, and its status
is `retired` for the current trusted closure (not a mathematical refutation).

## 2026-09-19 disposition update

The headline declarations were rechecked after registration with
`lake build Research.NoiseSelectedRectification.P2NSRSFiniteAllocatedSliceRectangleRefinement`.
Their printed axioms are only `propext`, `Classical.choice`, and `Quot.sound`; the
trusted transitive boundary includes them without `sorryAx` dependencies. The
older `retired for current trusted closure` label referred to the earlier
conservative import-chain audit and is superseded for these two declarations.
The separate `P2NSRSNearLevelFrozenGramInterface` remains untrusted and is not
used as evidence for any parent gate.
