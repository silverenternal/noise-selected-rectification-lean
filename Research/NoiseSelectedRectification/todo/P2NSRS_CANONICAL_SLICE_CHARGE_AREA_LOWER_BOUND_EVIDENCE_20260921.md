# Canonical slice-charge area lower bound: focused evidence

`P2NSRSCanonicalSliceChargeAreaLowerBound20260921.lean` has two checked
lemmas:

- `ennreal_mul_localArea_le_sliceCharge` turns a Hausdorff-area identity for a
  physical subfibre into a lower bound for one canonical slice charge;
- `ennreal_mul_actualSliceArea_le_sliceCharge` is the same statement with the
  subfibre named `actualSlice`.

Both conclusions require, as hypotheses, literal containment in the chosen
canonical allocated stratum slice, equality of the selected stratum dimension
with the Hausdorff dimension, and a pointwise lower bound for the actual
closed-grid `G_q` integrand.  These hypotheses are not derived from refined
allocation data.  The result supplies no positive-noise mass bound, product
measure transport, cylinder, envelope, or global G2-2 conclusion.

Focused validation on 2026-09-23:

```sh
lake env lean Research/NoiseSelectedRectification/P2NSRSCanonicalSliceChargeAreaLowerBound20260921.lean
```

The printed axiom reports for both lemmas contain only `propext`,
`Classical.choice`, and `Quot.sound`.
