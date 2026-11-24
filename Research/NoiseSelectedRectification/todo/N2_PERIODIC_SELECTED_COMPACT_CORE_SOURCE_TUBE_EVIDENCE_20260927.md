# Periodic original-selected finite head covers a physical sheet rectangle

`N2PeriodicSelectedCompactCoreSourceTube20260927.lean` instantiates the
existing generic compact-core tube lemma and finite raw-source to
least-index selected-prefix lemma for the **original** periodic canonical
allocation. In normal-first physical coordinates `(h,s) ↦ pairToPlane(s,h)`,
the preimages of its raw sources are open. Under the explicit canonical
`hnonescape` premise, every zero-sheet point `(0,s)` belongs to their union.

For any compact tangent set `K⊆ℝ`, the module proves that a finite original
raw-source head contains `(ball 0 δ) × K` for some `δ>0`. It then proves
the **same original selected allocation** has a finite initial head covering
that two-dimensional physical rectangle. Pairwise disjointness yields the
exact complement statement: every later selected cell avoids the rectangle.
These are three kernel-checked declarations with only `propext`,
`Classical.choice`, and `Quot.sound`.

The result is geometric coverage, not an epsilon-normalized selected-tail
bound. The later-cell complement is contained in a union of a physical
tangent tail and a positive-width normal band on the sheet tube; the former
has a uniform normalized bound in
`N2PeriodicSheetRescaledTangentTail20260927.lean`, while the latter's
Gaussian barrier is already proved in
`P1PeriodicMixedCodimensionSelection.lean`. A same-region integral handoff,
plus isolated/cemetery reassembly, remains to be checked. The positive
normal thickness may depend on `K`; no uniform-in-`K` radius is asserted.

Focused replay:

```sh
lake env lean Research/NoiseSelectedRectification/N2PeriodicSelectedCompactCoreSourceTube20260927.lean
```
