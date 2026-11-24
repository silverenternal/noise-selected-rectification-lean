# N1 affine fibrewise-disjointified ambient reassembly semantic audit (2026-09-24)

Status: **passed_scoped; literal alignment and kernel replay checked.**

## Literal-object table

| Role | Object in the middleware | Alignment |
| --- | --- | --- |
| index | `p : ℕ × ℕ` | conclusion uses the identical `p` |
| temporary encoding | `Nat.pair p.1 p.2` | used only by `disjointifyCover`; `Nat.unpair_pair` recovers `p` |
| tangent owner | `pairDisjointifiedTangentBase base p` | subset of the same encoded parent base |
| normal window | one caller-supplied `normalWindow : Set ℝ` | retained in every product cell |
| coordinate cell | `normalWindow ×ˢ pairDisjointifiedTangentBase base p` | no ambient subtraction |
| physical cell | exact preimage under `affineSheetGlobalProductCoordinate` | same cell in local integral and global union |
| physical measure | `volume : Measure Plane` | unchanged |
| coordinate measure | `(volume : Measure ℝ).prod volume` | exact registered global COV measure |
| physical weight | one caller-supplied `Plane → ℝ≥0∞` | unchanged across all indices |
| coefficient | `c p.1` | same anchored component as the one-time charge theorem |
| charge set | `affineJointImage A hnonescape hne p` | identical pair-indexed cross-image |
| global charge | existing `intrinsicMeasure ... zeroFibre` | supplied by the registered one-time theorem |

## Valid compositions

Pairwise disjointness is proved first in the tangent base, then in the product
cell, then transported by preimage to the physical plane.  No injectivity is
needed for disjointness under preimage.  Global invertibility is used only to
prove that the coordinate trace of each physical cell equals its original
product cell, so the raw/frozen COV has literal source and target sets.

The restriction theorem uses only `lintegral_mono_set`; therefore a parent
same-index local estimate descends without changing the right-hand
cross-image.  The final theorem passes the generated measurable/disjoint cell
family directly to
`lintegral_iUnion_affineCells_le_normalConstant_mul_intrinsicMeasure`.

## Non-compositions

- The one-cell compact-sandwich existential cannot be reindexed into an
  all-pair family.
- Index-dependent normal windows cannot be silently replaced by the common
  `normalWindow` used here.
- Index-dependent finite constants do not yield one finite
  `normalConstant` without a proved uniform envelope or summable weighted
  alternative.
- The raw/frozen COV identity does not identify the live Gaussian inverse-COV
  density on every cell.
- Tangent-base disjointification does not itself prove containment in any
  existing selected-source local square.

Thus the unique upstream cut is the all-pair, same-cell, uniform local-bound
producer plus its literal containment.  The downstream index/measure/charge
aggregation is supplied by this middleware.
