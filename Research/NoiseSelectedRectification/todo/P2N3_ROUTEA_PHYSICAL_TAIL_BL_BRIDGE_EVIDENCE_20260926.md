# Route-A physical-tail-to-BL bridge (2026-09-26)

`P2N3RouteAPhysicalTailBLBridge20260926.lean` contains
`boundedLipschitzConverges_of_physical_tail_comparisons` and its actual
Route-A specialization
`boundedLipschitzConverges_of_routeA_certified_triple_tail`.

The theorem takes one uniform `ENNReal` finite-head bound on a physical tail,
converts that bound to a real error at any positive tolerance, and uses it for
**both** the literal posterior observable and the limit-law observable on the
same head. Together with fixed-cell limits, this proves
`BoundedLipschitzConverges law limitLaw`. The specialization calls the actual
`N2N3RouteACommonMajorant` producer, so embedding, physical measure
domination, finite source majorant, and pullback envelopes are all consumed by
the BL proof through the common physical head. Unlike the earlier Route-A
final conjunction, this is a genuine analytic dependency.

Two assumptions remain caller obligations: `hlaw` must bound the genuine
posterior omitted observable by `physicalTail head (aOf e)`, and `hlimit` must
bound the limit-law omitted observable by `physicalTail head a₀`. The file does
not derive either from NSR geometry, normalization, or physical image/coarea
transport. These are exactly the missing typed bridge premises in
`todo/ROUTE_A_FINAL_THEOREM_DEPENDENCY_AUDIT_20260926.md`.

Focused `lake env lean` passes for both declarations; `#print axioms` reports
only `propext`, `Classical.choice`, and `Quot.sound`.
