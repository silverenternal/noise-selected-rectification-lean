# G2-2 cylindrical refined-cell audit

The direct result is kernel-checked in
`G2_2ZeroFibreSubcellCylinder20260921.lean`:

```lean
isCylindricalNormalDomain_of_subset_zeroFibre
```

For a canonical owned COV source subcell `cell`, if
`cell ⊆ data.zeroFibre`, its canonical coordinate representative is exactly a
cylinder with singleton frozen normal window and tangent domain equal to
`canonicalOwnedBaseFootprint`.  The proof uses the canonical source ownership
contract to identify every zero-fibre point with the selected stratum, then
identifies its rank-selected normal coordinate with the frozen coordinate.

This does **not** extend to refined ambient cells.  The current allocation is

```lean
U x = zeroFibreCanonicalSource ... x ∩ commonWindow x
cell n = disjointifyCover U n
```

and its only geometric output is `cell n ⊆ U n`.  `U x` is open in ambient
space and includes positive normal directions.  The `disjointifyCover` step
also subtracts earlier ambient open sets.  No API conclusion says either
`cell n ⊆ zeroFibre` or that all its normal-coordinate tangent sections equal
its zero-normal section.  Those assertions are exactly the fields required by
`IsCylindricalNormalDomain.mem_iff`, respectively the weaker product
saturation condition.

Thus further shrinking an *ambient metric ball* to obtain inverse agreement
or chart validity cannot manufacture cylindrical geometry: it controls where
coordinates lie, while cylinder/product saturation controls how membership
factors across normal and tangent coordinates.  A completion needs a separate
normal-tube allocation which is defined as a chart inverse image of
`normalWindow ×ˢ tangentDomain`, together with a single-use base-charge
allocation.  The existing zero-fibre theorem can support slice geometry, but
not positive-normal mass transport.

Validation:

```sh
lake env lean Research/NoiseSelectedRectification/G2_2ZeroFibreSubcellCylinder20260921.lean
```

The printed axiom audit has only `propext`, `Classical.choice`, and
`Quot.sound`.
