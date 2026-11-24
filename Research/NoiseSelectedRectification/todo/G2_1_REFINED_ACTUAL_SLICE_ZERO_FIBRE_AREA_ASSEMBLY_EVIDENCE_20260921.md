# G2-1 refined actual-slice zero-fibre area assembly — 2026-09-21

`P2NSRSCountableTangentBallAreaReassembly20260921.lean` proves a complete
kernel-checked refined route: restricted local ball certificates define the
ambient common windows; Lindelöf selection and least-index disjointification
cover `zeroFibre`; every restricted Borel cell is an exact local
`actualZeroSlice` image; and countable additivity produces the normal-Gram
Hausdorff-area tsum.

The theorem `exists_refined_actualSlice_zeroFibre_area_assembly` assumes a
single tangent-kernel dimension `n` on `zeroFibre`.  This is necessary for one
Hausdorff measure and is kept explicit.  The result uses the new refined
allocation only and never identifies it with the legacy near-level allocation.
It therefore establishes a conditional global refined-area theorem, not the
unconditional NSR-S G2-1 gate.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSCountableTangentBallAreaReassembly20260921.lean
```

passed, with only `propext`, `Classical.choice`, and `Quot.sound` in the
printed axiom closure.
