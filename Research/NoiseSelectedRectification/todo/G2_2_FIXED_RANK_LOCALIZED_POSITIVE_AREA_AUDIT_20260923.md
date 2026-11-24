# G2-2 fixed-rank localized positive-area audit — 2026-09-23

## Kernel artifact

`G2_2FixedRankLocalizedPositiveArea20260923.lean` proves two versions of the
same elementary but necessary implication:

```text
positive-radius tangent ball
+ positive measurable normal-Gram density floor on its whole tangent cell
+ exact Hausdorff/area formula for the actual slice image
→ positive intrinsic Hausdorff mass of that image.
```

The generic theorem is
`positive_hausdorffMeasure_image_of_tangentBall_density_floor`; its NSR-S
instantiation is
`positive_actualZeroSlice_area_of_tangentBall_density_floor`.

The proof rewrites `μHE[finrank E]` as finite-dimensional Euclidean volume,
uses positivity of a nonempty metric ball, monotonicity to obtain positive
mass of the tangent cell, and bounds the area integral below by
`c * μHE[tangentCell]`.  It uses no `sorry` and its printed axiom reports are
only `propext`, `Classical.choice`, and `Quot.sound`.

## Scope review

This is a correct **conditional local positive-area certificate**.  It does
not infer any of its substantive hypotheses:

- An anchor in a localized slice supplies nonemptiness only.  A singleton has
  zero `n`-Hausdorff mass for positive `n`.
- Ambient openness of a refined/canonical allocated cell does not show that
  its intersection with the zero fibre contains an open tangent ball.
- `normalGramFactor > 0` pointwise does not by itself provide the stated
  measurable uniform ENNReal lower floor on a tangent cell.
- The current fixed-rank localization certificate supplies a Borel image and
  exact area identity, but not tangent-ball occupancy or such a density
  floor.
- No canonical slice-charge, product disintegration, physical Gaussian mass,
  tail estimate, or NSR-S limit follows.

Thus the active G2-2 disposition remains **in_progress**.  The next genuine
geometric obligation is to derive a tangent-domain ball (or another
positive-Hausdorff-mass subcell) for a literal fixed-rank localized
local/canonical slice while retaining its canonical-slice containment and a
measurable normal-Gram floor.

## Focused verification

```sh
lake env lean \
  Research/NoiseSelectedRectification/G2_2FixedRankLocalizedPositiveArea20260923.lean
```

passed on 2026-09-23.  This audit makes no global replay, coverage, or
publication claim.
