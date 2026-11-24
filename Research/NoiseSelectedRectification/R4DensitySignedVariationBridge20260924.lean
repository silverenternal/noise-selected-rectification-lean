import Mathlib
import Research.NoiseSelectedRectification.R4DensityHalfL1TV20260924
import Research.NoiseSelectedRectification.R7FixedReferenceSignedVariationBridge20260924
import Research.NoiseSelectedRectification.R7SignedMeasureVariationAPIAtom20260923

/-!
# R4 common-Lebesgue density to signed-variation bridge

This module concerns arbitrary nonnegative integrable real functions on the
literal Lebesgue reference.  It does **not** assert that the R4 raw expression
is nonnegative under the hypotheses of the display-(14) theorem.
-/
namespace VPSP.R4DensitySignedVariationBridge20260924
noncomputable section

open MeasureTheory
open scoped ENNReal
open VPSP.R4DensityHalfL1TV20260924
open VPSP.R7FixedReferenceSignedVariationBridge20260924
open VPSP.R7SignedMeasureVariationAPIAtom20260923

/-- The positive measure represented by a nonnegative R4 Lebesgue density. -/
abbrev r4DensityMeasure (p : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun y => ENNReal.ofReal (p y)

/-- The signed-density half variation on the literal R4 Lebesgue reference. -/
abbrev r4SignedDensityHalfVariation (p q : ℝ → ℝ) : ℝ :=
  realDensitySignedHalfVariation volume p q

/-- For integrable densities, the explicit R4 half-`L¹` functional is exactly
half the variation mass of their signed Lebesgue density difference. -/
theorem r4SignedDensityHalfVariation_eq_r4DensityTV
    {p q : ℝ → ℝ} (hp : Integrable p volume) (hq : Integrable q volume) :
    r4SignedDensityHalfVariation p q = r4DensityTV p q := by
  change realDensitySignedHalfVariation volume p q = r4DensityTV p q
  rw [realDensitySignedHalfVariation_eq_half_l1 volume p q hp hq]
  rfl

/-- With pointwise nonnegative densities, the signed density difference is
exactly the difference of the two positive `withDensity` measures. -/
theorem r4DensityMeasure_signed_sub_eq
    {p q : ℝ → ℝ} (hp : Integrable p volume) (hq : Integrable q volume)
    (hp_nonneg : ∀ y, 0 ≤ p y) (hq_nonneg : ∀ y, 0 ≤ q y) :
    letI : IsFiniteMeasure (r4DensityMeasure p) :=
      isFiniteMeasure_withDensity_ofReal hp.hasFiniteIntegral
    letI : IsFiniteMeasure (r4DensityMeasure q) :=
      isFiniteMeasure_withDensity_ofReal hq.hasFiniteIntegral
    (r4DensityMeasure p).toSignedMeasure - (r4DensityMeasure q).toSignedMeasure =
      realDensitySignedDifference volume p q := by
  exact realDensityMeasure_signed_sub_eq volume p q hp hq hp_nonneg hq_nonneg

#print axioms r4SignedDensityHalfVariation_eq_r4DensityTV
#print axioms r4DensityMeasure_signed_sub_eq
end
end VPSP.R4DensitySignedVariationBridge20260924
