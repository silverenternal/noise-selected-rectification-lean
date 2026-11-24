import Research.NoiseSelectedRectification.N1AffineJointImageTangentBaseProducer20260924
import Research.NoiseSelectedRectification.G1_2AffineSheetContinuousFloorAllocation20260924
import Research.NoiseSelectedRectification.N1AffineCramerNormalGram20260924

/-!
# Coefficient-direction audit for affine fibrewise reassembly

The concrete owned tangent base has unweighted volume exactly equal to the
ambient `H¹` measure of its same-index cross-image.  Multiplying that area by
a floor coefficient `c i` is therefore an upper bound for the unweighted base
only when `1 ≤ c i` (apart from zero or infinite area degeneracies).

The continuous-floor producer supplies the opposite kind of information:
`0 < c i` and `c i ≤ intrinsicDensity` on its floor domain.  It does not
supply `1 ≤ c i`.  The constructive coefficient used by the underlying
local-floor proof is a half Gaussian-over-Gram value and is strictly below
one for the affine sheet.

The valid replacement keeps an actual tangent density `baseWeight` in the
local integral and proves `baseWeight ≤ c i` on the same base.  Integrating
that pointwise bound yields `c i * H¹(crossImage)` without pretending that
the unweighted base volume itself contains a factor `c i`.
-/

namespace VPSP.N1AffineCoefficientDirectionMiddleware20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSClosedGridTaylor
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2LocalIntrinsicGqDensityFloor20260923
open VPSP.G1_2AffineSheetContinuousFloorAllocation20260924
open VPSP.N1AffineCramerNormalGram20260924
open VPSP.N1AffineJointImageTangentBaseProducer20260924
open VPSP.N1AffineFibrewiseDisjointifiedAmbientReassembly20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- Exact finite-positive scalar cancellation.  The zero and infinity cases
are intentionally excluded because they erase coefficient information. -/
theorem area_le_coefficient_mul_area_iff_one_le
    (area coefficient : ℝ≥0∞) (harea_pos : 0 < area)
    (harea_top : area < ∞) :
    area ≤ coefficient * area ↔ 1 ≤ coefficient := by
  simpa only [one_mul] using
    (ENNReal.mul_le_mul_iff_left harea_pos.ne' harea_top.ne :
      1 * area ≤ coefficient * area ↔ 1 ≤ coefficient)

/-- At zero area the desired inequality is vacuous and carries no coefficient
information. -/
theorem zero_area_le_coefficient_mul_zero (coefficient : ℝ≥0∞) :
    (0 : ℝ≥0∞) ≤ coefficient * 0 := by simp

/-- At infinite area the inequality remembers only that the coefficient is
nonzero; it still does not characterize `1 ≤ coefficient`. -/
theorem top_le_coefficient_mul_top_iff_ne_zero (coefficient : ℝ≥0∞) :
    (∞ : ℝ≥0∞) ≤ coefficient * ∞ ↔ coefficient ≠ 0 := by
  constructor
  · intro h hzero
    subst coefficient
    simp at h
  · intro hne
    rw [ENNReal.mul_top hne]

/-- Specialization to the concrete same-pair tangent base. -/
theorem volume_pairBase_le_coefficient_mul_H1_iff_one_le
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (c : ℕ → ℝ≥0∞) (p : ℕ × ℕ)
    (hpositive : 0 < Measure.euclideanHausdorffMeasure 1
      (affineJointImage A hnonescape hne p))
    (hfinite : Measure.euclideanHausdorffMeasure 1
      (affineJointImage A hnonescape hne p) < ∞) :
    volume (pairDisjointifiedTangentBase
      (affineJointImageTangentBase A hnonescape hne) p) ≤
        c p.1 * Measure.euclideanHausdorffMeasure 1
          (affineJointImage A hnonescape hne p) ↔
      1 ≤ c p.1 := by
  rw [volume_pairDisjointified_affineJointImageTangentBase_eq_H1]
  exact area_le_coefficient_mul_area_iff_one_le _ _ hpositive hfinite

/-- A typed countermodel to the public continuous-floor field implication:
strict positivity and domination by a density do not imply `1 ≤ c`. -/
theorem positive_floor_below_density_does_not_force_one_le :
    ∃ c density : ℝ≥0∞,
      0 < c ∧ c ≤ density ∧ ¬ 1 ≤ c := by
  refine ⟨(1 / 2 : ℝ≥0∞), 1, by norm_num, by norm_num, ?_⟩
  norm_num

/-- The explicit half-principal coefficient used by the underlying local
floor construction before existential packaging. -/
def affineHalfPrincipalFloorCoefficient (x : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal
    ((affineSheetNSRSSkeleton.gaussianWeight x /
      affineSheetNSRSSkeleton.normalGram x) / 2)

theorem affineHalfPrincipalFloorCoefficient_pos (x : Plane) :
    0 < affineHalfPrincipalFloorCoefficient x := by
  unfold affineHalfPrincipalFloorCoefficient
  apply ENNReal.ofReal_pos.mpr
  rw [affineSheetNSRSSkeleton_normalGram_eq_one, div_one]
  exact div_pos (by
    unfold NSRSFibreSkeleton.gaussianWeight
    exact Real.exp_pos _) (by norm_num)

/-- In the actual affine model the constructive local-floor coefficient is
strictly below one at every point, not merely on a remote asymptotic cell. -/
theorem affineHalfPrincipalFloorCoefficient_lt_one (x : Plane) :
    affineHalfPrincipalFloorCoefficient x < 1 := by
  unfold affineHalfPrincipalFloorCoefficient
  rw [affineSheetNSRSSkeleton_normalGram_eq_one, div_one,
    ENNReal.ofReal_lt_one]
  have hgauss : affineSheetNSRSSkeleton.gaussianWeight x ≤ 1 := by
    unfold NSRSFibreSkeleton.gaussianWeight
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
  linarith

/-- The same coefficient is nevertheless a valid pointwise lower coefficient
for the affine intrinsic `G_q` density at its anchor.  Thus being a legitimate
floor coefficient gives no `1 ≤ c` direction. -/
theorem affineHalfPrincipalFloorCoefficient_le_intrinsicDensity
    (q : ℕ) (x : Plane) :
    affineHalfPrincipalFloorCoefficient x ≤ ENNReal.ofReal
      (closedGridDerivedIntrinsicGqIntegrand q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 x) := by
  unfold affineHalfPrincipalFloorCoefficient
  apply ENNReal.ofReal_le_ofReal
  have hprincipal :=
    gaussian_div_normalGram_le_closedGridDerivedIntrinsicGqIntegrand
      q affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 x (by
        rw [affineSheetNSRSSkeleton_normalGram_eq_one]
        norm_num)
  have hprincipal_pos : 0 <
      affineSheetNSRSSkeleton.gaussianWeight x /
        affineSheetNSRSSkeleton.normalGram x := by
    rw [affineSheetNSRSSkeleton_normalGram_eq_one, div_one]
    unfold NSRSFibreSkeleton.gaussianWeight
    exact Real.exp_pos _
  linarith

/-- Correct coefficient middleware: retain the true base density and prove it
is pointwise at most the floor coefficient on the same concrete owned base. -/
theorem lintegral_baseWeight_le_coefficient_mul_sameCrossImage
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (c : ℕ → ℝ≥0∞) (p : ℕ × ℕ)
    (baseWeight : ℝ → ℝ≥0∞) (_hmeas : Measurable baseWeight)
    (hweight : ∀ t ∈ pairDisjointifiedTangentBase
      (affineJointImageTangentBase A hnonescape hne) p,
      baseWeight t ≤ c p.1) :
    (∫⁻ t in pairDisjointifiedTangentBase
      (affineJointImageTangentBase A hnonescape hne) p,
      baseWeight t ∂volume) ≤
      c p.1 * Measure.euclideanHausdorffMeasure 1
        (affineJointImage A hnonescape hne p) := by
  calc
    (∫⁻ t in pairDisjointifiedTangentBase
        (affineJointImageTangentBase A hnonescape hne) p,
        baseWeight t ∂volume) ≤
        ∫⁻ _t in pairDisjointifiedTangentBase
          (affineJointImageTangentBase A hnonescape hne) p,
          c p.1 ∂volume := by
      apply setLIntegral_mono measurable_const
      exact hweight
    _ = c p.1 * volume (pairDisjointifiedTangentBase
          (affineJointImageTangentBase A hnonescape hne) p) := by
      exact setLIntegral_const _ _
    _ = c p.1 * Measure.euclideanHausdorffMeasure 1
          (affineJointImage A hnonescape hne p) := by
      rw [volume_pairDisjointified_affineJointImageTangentBase_eq_H1]

end
end VPSP.N1AffineCoefficientDirectionMiddleware20260924

#print axioms VPSP.N1AffineCoefficientDirectionMiddleware20260924.area_le_coefficient_mul_area_iff_one_le
#print axioms VPSP.N1AffineCoefficientDirectionMiddleware20260924.top_le_coefficient_mul_top_iff_ne_zero
#print axioms VPSP.N1AffineCoefficientDirectionMiddleware20260924.volume_pairBase_le_coefficient_mul_H1_iff_one_le
#print axioms VPSP.N1AffineCoefficientDirectionMiddleware20260924.positive_floor_below_density_does_not_force_one_le
#print axioms VPSP.N1AffineCoefficientDirectionMiddleware20260924.affineHalfPrincipalFloorCoefficient_lt_one
#print axioms VPSP.N1AffineCoefficientDirectionMiddleware20260924.affineHalfPrincipalFloorCoefficient_le_intrinsicDensity
#print axioms VPSP.N1AffineCoefficientDirectionMiddleware20260924.lintegral_baseWeight_le_coefficient_mul_sameCrossImage
