# Periodic Sheet Explicit Owner Mass Evidence

`P2NSRSPeriodicSheetExplicitOwnerMass.lean` proves a scoped positive result
for the concrete periodic mixed-codimension witness.

The physical sheet tube is exactly the image of the literal product domain
`R x [-1/2, 1/2]` under the identity coordinate.  Every point of that tube
has unique allocated owner `0` in the existing ambient periodic allocation.
The actual normalized posterior mass of this explicit owner tends to one as
the noise tends to zero from above.

The proof uses the already-validated selection bound for the complement of
the fixed half-width normal tube and the normalized-density identity.  It
does not identify this physical product owner with a rank-selected local
inverse, its charge with the closed-grid `G_q` integrand, or either statement
with a general NSR-S owner theorem.

Validation completed on 2026-09-15:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSPeriodicSheetExplicitOwnerMass.lean
```

The command exited `0`.  Printed axioms for all three exported theorems were
exactly `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.
The validated source SHA-256 is
`1a5ba9ceb9781c8d11fe90758f77bcba36caca1a657d7987c3d65bd465296976`.
