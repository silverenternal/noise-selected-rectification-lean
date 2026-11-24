# G1: bare cell-envelope equivalence evidence

New implementation: `P2BareCellEnvelope.lean`.
Blueprint: `todo/G1_BARE_CELL_ENVELOPE_BLUEPRINT.md`.

For a countable measurable disjoint partition and an a.e.-measurable
nonnegative integrand, the new theorem proves:

```text
HasSummableCellEnvelope mu C g
  iff integral of g over the union of C is finite.
```

The named-domain corollary explicitly requires `union C = domain`; covering
only part of the domain cannot establish global integrability. The reverse
implication chooses every envelope equal to `g`, and the forward implication
uses integral monotonicity and countable additivity. This is a new Lean
comparison result, not a recheck of an existing witness.

Focused command from the repository root:

```text
lake env lean Research/NoiseSelectedRectification/P2BareCellEnvelope.lean \
  -o /tmp/P2BareCellEnvelope.olean
```

Exit code `0`; both equivalence declarations have only `propext`,
`Classical.choice`, `Quot.sound`. The module is registered in the default
build and the transitive trusted-boundary imports.

**Decision:** strict separation from this *unrestricted* measurable envelope
predicate is `failed`: the equivalence is proved. This does not retire NSR-S
and does not settle equivalence with a prescribed finite-noise physical
majorant. The latter must specify the real charts, cells, Jacobian/density
comparison, noise scaling and uniform quantifiers; G1-2 remains `in_progress`.
