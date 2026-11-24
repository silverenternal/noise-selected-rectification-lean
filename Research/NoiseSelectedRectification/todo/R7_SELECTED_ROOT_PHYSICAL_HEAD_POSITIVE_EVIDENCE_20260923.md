# R7 selected-root physical head: literal positive raw mass (2026-09-23)

Source: `R7SelectedRootPhysicalHeadPositive20260923.lean`.

## Statement proved

For every `L beta : ℝ`, `T : ℕ → ℝ`, and `n : ℕ`, the literal cutoff
condition

```lean
hT : 0 < T n
```

implies

```lean
0 < r7SelectedRootPhysicalRawHeadMass L beta T n
```

in theorem
`VPSP.R7SelectedRootPhysicalHeadPositive20260923.r7SelectedRootPhysicalRawHeadMass_pos`.

No positivity, absolute-continuity, or mass hypothesis is added as an input.

## Literal witness and argument

The proof uses the explicit open rectangle

```text
R = (0, sqrt (T n)) × (0, 1).
```

1. `volume.prod volume R > 0` follows exactly from `Measure.prod_prod` and
   `Real.volume_Ioo`; both interval widths are positive under `hT`.
2. `R ⊆ {z | 0 < z.1^2 ∧ z.1^2 ≤ T n}` follows from
   `0 < x < sqrt (T n)` and `Real.sq_sqrt`.
3. The raw measure is unfolded to its literal
   `(volume.prod volume).withDensity (ENNReal.ofReal ∘ scalarPhysicalRawDensity)`.
   `setLIntegral_pos_iff` applies because the existing pointwise theorem
   `scalarPhysicalRawDensity_pos` makes the density nonzero at every point of
   `R`.
4. Monotonicity transports the positive raw mass of `R` to the named head.

Thus this is a direct product-Lebesgue/density proof.  It does not invoke the
square-coordinate target transport, an unproved branch Jacobian, or a
head-normalization hypothesis.

## Focused verification

```text
lake env lean Research/NoiseSelectedRectification/R7SelectedRootPhysicalHeadPositive20260923.lean
```

passed on 2026-09-23.  The three printed declarations depend only on Lean's
standard `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`, custom
axiom, or opaque source appears.

## Scope

This supplies the previously missing positivity premise for the separately
normalized selected-root candidate whenever `T n > 0`.  It proves neither a
physical `L¹` transport identity nor an identification of omitted physical
head mass with the equation-(49) tail.
