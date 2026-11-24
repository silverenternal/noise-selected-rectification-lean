# R7 finite normal-scale `ENNReal` map evidence — 2026-09-23

## Certified atom

`R7FiniteNormalScaleMap20260923.lean` proves, for `a > 0`, `eps > 0`, and
any closed finite target window `Icc c d`, the measure identity

```text
map (y ↦ a*y/eps)
  (volume.restrict ((y ↦ a*y/eps) ⁻¹' Icc c d))
= ((volume.withDensity (eps/a)).restrict (Icc c d)).
```

The generic theorem `map_normalScale_eq_target_of_finite` states the same
result for an arbitrary measurable window once the two displayed restricted
measures are explicitly finite.  `map_normalScale_source_Icc_eq_target`
proves those finiteness obligations for every `Icc c d` rather than assuming
them.

## Proof route

1. Recast each Borel target set as a real indicator integral on the restricted
   source and target measures.
2. Apply the existing exact Bochner atom
   `integral_comp_normalRescale`.
3. Use `map_eq_of_indicator_integral_eq`; finite source and target masses keep
   `ENNReal.toReal` injective.
4. Bound the source inverse interval by
   `Icc ((eps/a)*c) ((eps/a)*d)` and bound the constant-density target by a
   finite interval mass.

## Scope boundary

This is a fixed-fibre **Lebesgue** Jacobian transport.  It is not yet the
literal R7 fibre-density pushforward: the next atom must put
`scalarStandardGaussianDensity y * scalarLogTailFibreLikelihood a eps y`
on the source and its rescaled kernel on the target, establish their finite
window masses, and then supply that equality to `map_skew_eq_bind`.  No
2-dimensional physical posterior, tagged-square composition, or TV statement
is claimed here.

## Replay evidence

- `lake build FlowAArchitectureProofs`: pass, 9,671 jobs.
- `lake env lean scripts/NSRTrustedBoundary.lean`: pass, 13,344 declarations.
- `bash scripts/check_nsr_trusted_boundary.sh`: pass; only standard Lean
  foundations (`propext`, `Classical.choice`, `Quot.sound`).
- Audit coverage: 531 cited sources, 1,021 local import-closure sources,
  0 missing and 0 uncovered.
- Snapshot: `NSR_AUDIT_COVERAGE_SNAPSHOT_20260923_finite_normal_scale.json`,
  SHA-256 `e28fb3ffa6bdcd802d543a6464cc56235e32f793f78c92597820d54db1608bb9`.
- `rg -n '\\bsorry\\b|sorryAx' --glob '*.lean' Research/NoiseSelectedRectification`
  and `git diff --check`: pass.
