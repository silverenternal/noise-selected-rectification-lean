# R4 coalescing Voronoi Gaussian half-space mass evidence (2026-09-19)

## Kernel-checked artifact

`R4CoalescingVoronoiGaussianHalfspaceMassAtom20260919.lean` proves three
fixed-scale results for positive contact separation `l`:

* the weighted nearest-contact Gaussian set integral on `Iic (l / 2)` is
  exactly the left contact value times the left Gaussian profile;
* the corresponding integral on `Ioi (l / 2)` is exactly the right contact
  value times the translated Gaussian profile;
* under explicit nonnegativity and finite-cap assumptions, the two branch
  integrals recombine to the whole-line weighted envelope integral.

The proof uses the previously checked pointwise Voronoi branch identities and
`setIntegral_union`; it makes no moving-scale, posterior, TV, or NSR-S claim.

## Replay

From repository root:

```text
lake env lean Research/NoiseSelectedRectification/R4CoalescingVoronoiGaussianHalfspaceMassAtom20260919.lean
```

passes. The three printed axiom reports contain only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.
