# Affine aligned Gaussian normal-tube blueprint (2026-09-24)

## Atomic objective

For one literal `AffineAlignedFirstNormalTubeCell P`, compose the exact live
physical inverse-COV theorem with the exact aligned normal-tube charge
consumer.  The conclusion must integrate `affineAlignedPhysicalWeight P`
over `P.cell` and bound it by the canonical label-zero `sliceCharge` stored by
the same `P`.

## Literal-object contract

The composition shares, definitionally:

* `P.R.A` and anchored index `0`;
* `P.cell` and its stored centre;
* the derivative-selected product equivalence at that centre;
* `affineAlignedLiveInverseCOVDensity P prior epsilon`;
* the canonical product subcell and product Lebesgue measure;
* canonical child index `0` and the `q` carried by `P`.

No global raw rectangle, synthetic frozen seed, alternate allocation, cell,
centre, density, or measure may be substituted.

## Proof skeleton

1. Apply `P.lintegral_cell_le_normalConstant_mul_sliceCharge` with the named
   physical weight and live inverse-COV density.
2. Discharge its COV equality using
   `P.lintegral_physicalWeight_eq_frozenHaar` with the identical local window
   and analytic hypotheses.
3. Pass the cylindrical domain, live/frozen product envelope, measurability,
   normal integral, and stored floor-weight domination unchanged.

## Failure gate and non-claims

The theorem must retain inverse agreement/`C¹`, both integrability premises,
coordinate-cell and live-product measurability, cylinder saturation,
live/frozen envelope, normal-integral control, and base-weight domination.
It proves no such premise and no posterior normalization or tail theorem.

## Acceptance

Focused Lean replay passes without `sorry`/`admit`; `#print axioms` reports
only `propext`, `Classical.choice`, and `Quot.sound`; semantic audit confirms
all displayed objects are literal-identical across the single composition.
