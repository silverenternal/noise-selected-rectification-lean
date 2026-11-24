# R2 local rectangle to actual sublevel evidence

Module: `R2LocalRectangleSublevel.lean`.

Verified declarations:

1. `lower_sublevelMass_of_subset` transfers a lower mass of an arbitrary
   subset into the corresponding literal residual sublevel mass.
2. `lower_sublevelMass_of_local_mass` packages that transfer for a
   scale-indexed family of local sets and an `epsilon^q` lower mass bound.
3. `exists_inverseNormalSlab_subset_residualSublevel` derives from the
   existing F-derived inverse residual upper estimate a radius `r`, a
   nonnegative `L`, and the inclusion of the normal `epsilon`-slab inside
   `{z | ||residual z|| <= L epsilon}`.

Focused verification passed on 2026-09-14:

```text
lake env lean Research/NoiseSelectedRectification/R2LocalRectangleSublevel.lean
```

The printed axiom boundary for all three declarations is exactly `propext`,
`Classical.choice`, and `Quot.sound`.  The module has no `sorry` or custom
axiom.  It records a local geometric bridge only; a moving-slab prior-mass
lower bound remains required before any R2 sublevel power law is claimed.
