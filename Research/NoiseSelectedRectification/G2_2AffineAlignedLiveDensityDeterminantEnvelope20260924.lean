import Research.NoiseSelectedRectification.G2_2AffineAlignedPhysicalInverseCOV20260924
import Research.NoiseSelectedRectification.G2_2AffineAlignedCoupledEnvelopeMiddleware20260924
import Research.NoiseSelectedRectification.G2_2AffineAlignedNormalWindowIntegral20260924

/-!
# A determinant envelope for the literal aligned live density

This module bounds the actual selected-local-inverse density, rather than a
raw/global replacement.  Gaussian and likelihood factors are removed by
their pointwise upper bound one.  The remaining typed input is exactly a
bound for the determinant of the same selected local inverse at the same
frozen-Haar preimage.
-/

namespace VPSP.G2_2AffineAlignedLiveDensityDeterminantEnvelope20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSCanonicalPhysicalRegion VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.P2LinearProductRescaling
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924
open VPSP.G2_2AffineAlignedFirstCylinderSaturation20260924
open VPSP.G2_2AffineAlignedCoupledEnvelopeMiddleware20260924
open VPSP.G2_2AffineAlignedNormalWindowIntegral20260924

noncomputable section

set_option maxHeartbeats 1200000

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The literal determinant factor occurring inside the aligned live density.
Keeping it named prevents a later bound from silently changing the selected
centre, local inverse, or derivative equivalence. -/
def affineAlignedLiveInverseDeterminant
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) (w : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal |(fderiv ℝ (fun v =>
    euclideanRankSelectedProductCoordinateLocalInverse
      affineSheetNSRSSkeleton.forward
      (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
      (P.R.A.allocation.anchored.center 0 : Plane)
      ((euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane)) v)) w).det|

/-- The affine ambient Gaussian factor is bounded by one at every point. -/
theorem affineSheet_gaussianWeight_le_one (y : Plane) :
    affineSheetNSRSSkeleton.gaussianWeight y ≤ 1 := by
  unfold NSRSFibreSkeleton.gaussianWeight
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)

/-- Removing only the two factors which are genuinely bounded by one leaves
the exact selected-local-inverse determinant and the actual prior constant.
No global coordinate or raw density occurs in this estimate. -/
theorem affineAlignedLiveInverseCOVDensity_le_determinant_mul_prior
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (w : Plane) :
    affineAlignedLiveInverseCOVDensity P prior epsilon w ≤
      affineAlignedLiveInverseDeterminant P w *
        ENNReal.ofReal prior.normalizingConstant := by
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse
    affineSheetNSRSSkeleton.forward
    (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
    (P.R.A.allocation.anchored.center 0 : Plane)
  let e := euclideanRankSelectedProductDerivativeEquiv
    affineSheetNSRSSkeleton.forward
    (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
    (P.R.A.allocation.anchored.center 0 : Plane)
  let y := Xi (e w)
  have hdet : 0 ≤ |(fderiv ℝ (fun v => Xi (e v)) w).det| := abs_nonneg _
  have hc : 0 ≤ prior.normalizingConstant := prior.normalizingConstant_pos.le
  have hg0 : 0 ≤ affineSheetNSRSSkeleton.gaussianWeight y := Real.exp_nonneg _
  have hg1 : affineSheetNSRSSkeleton.gaussianWeight y ≤ 1 :=
    affineSheet_gaussianWeight_le_one y
  have hl := residualGaussianLikelihood_nonneg_le_one
    affineSheetNSRSSkeleton hepsilon y
  have hinner :
      (prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight y) *
          residualGaussianLikelihood affineSheetNSRSSkeleton epsilon y ≤
        prior.normalizingConstant := by
    calc
      (prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight y) *
          residualGaussianLikelihood affineSheetNSRSSkeleton epsilon y ≤
          prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight y := by
        exact mul_le_of_le_one_right (mul_nonneg hc hg0) hl.2
      _ ≤ prior.normalizingConstant := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hg1 hc
  change ENNReal.ofReal
      (|(fderiv ℝ (fun v => Xi (e v)) w).det| *
        ((prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight y) *
          residualGaussianLikelihood affineSheetNSRSSkeleton epsilon y)) ≤ _
  rw [affineAlignedLiveInverseDeterminant, ← ENNReal.ofReal_mul hdet]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hinner hdet)

/-- The exact frozen derivative equivalence used by the aligned cell. -/
abbrev affineAlignedSelectedDerivativeEquiv
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :=
  euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
    (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
    (P.R.A.allocation.anchored.center 0 : Plane)

/-- The frozen Haar constant paired with the exact aligned derivative
equivalence. -/
def affineAlignedFrozenHaarFactor
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) : ℝ≥0∞ :=
  linearProductHaarFactor
    ((affineAlignedSelectedDerivativeEquiv P).trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (SourceNormal affineSheetNSRSSkeleton
          (P.R.A.allocation.anchored.center 0 : Plane))
        (SourceTangent affineSheetNSRSSkeleton
          (P.R.A.allocation.anchored.center 0 : Plane))))

/-- Pointwise live-density control after the literal frozen-Haar pullback.
The determinant is evaluated at exactly the ambient preimage occurring in the
definition of `frozenHaarPulledProductDensity`. -/
theorem frozenHaarPulled_affineAlignedLiveDensity_le
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (p : SourceNormal affineSheetNSRSSkeleton
          (P.R.A.allocation.anchored.center 0 : Plane) ×
        SourceTangent affineSheetNSRSSkeleton
          (P.R.A.allocation.anchored.center 0 : Plane)) :
    frozenHaarPulledProductDensity (affineAlignedSelectedDerivativeEquiv P)
        (affineAlignedLiveInverseCOVDensity P prior epsilon) p ≤
      affineAlignedFrozenHaarFactor P *
        (affineAlignedLiveInverseDeterminant P
          ((affineAlignedSelectedDerivativeEquiv P).symm (WithLp.toLp 2 p)) *
            ENNReal.ofReal prior.normalizingConstant) := by
  unfold frozenHaarPulledProductDensity affineAlignedFrozenHaarFactor
  exact mul_le_mul_left'
    (affineAlignedLiveInverseCOVDensity_le_determinant_mul_prior
      P prior hepsilon
      ((affineAlignedSelectedDerivativeEquiv P).symm (WithLp.toLp 2 p))) _

/-- The total constant after supplying the one remaining selected-local-
inverse determinant bound. -/
def affineAlignedLiveEnvelopeConstant
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (H : ℝ≥0∞) : ℝ≥0∞ :=
  affineAlignedFrozenHaarFactor P * H *
    ENNReal.ofReal prior.normalizingConstant

/-- Constant normal factor, scaled so its product with the exact retained
tangent scale is the total live-density bound. -/
def affineAlignedLiveNormalEnvelope
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (H : ℝ≥0∞) :
    SourceNormal affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane) → ℝ≥0∞ :=
  fun _ => affineAlignedLiveEnvelopeConstant P prior H *
    (alignedEnvelopeBaseScale P)⁻¹

/-- The matching tangent factor is the literal positive truncation already
proved to lie below the retained cell coefficient. -/
abbrev affineAlignedLiveBaseWeight
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :=
  affineAlignedBaseWeight P

/-- A determinant bound on exact preimages gives the product envelope needed
by the aligned consumer, on the literal projected window and base footprint. -/
theorem affineAligned_liveDensity_productEnvelope_of_determinantBound
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (H : ℝ≥0∞)
    (hdet : ∀ p ∈ alignedNormalWindow P ×ˢ
      canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (P.R.A.allocation.anchored.center 0 : Plane) P.cell,
      affineAlignedLiveInverseDeterminant P
        ((affineAlignedSelectedDerivativeEquiv P).symm (WithLp.toLp 2 p)) ≤ H) :
    ∀ p ∈ alignedNormalWindow P ×ˢ
      canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (P.R.A.allocation.anchored.center 0 : Plane) P.cell,
      frozenHaarPulledProductDensity (affineAlignedSelectedDerivativeEquiv P)
          (affineAlignedLiveInverseCOVDensity P prior epsilon) p ≤
        affineAlignedLiveNormalEnvelope P prior H p.1 *
          affineAlignedLiveBaseWeight P p.2 := by
  intro p hp
  apply (frozenHaarPulled_affineAlignedLiveDensity_le P prior hepsilon p).trans
  have hbound := mul_le_mul_left'
    (mul_le_mul_right' (hdet p hp) (ENNReal.ofReal prior.normalizingConstant))
    (affineAlignedFrozenHaarFactor P)
  apply hbound.trans_eq
  unfold affineAlignedLiveNormalEnvelope affineAlignedLiveBaseWeight
  unfold affineAlignedBaseWeight affineAlignedLiveEnvelopeConstant
  have hpos := alignedEnvelopeBaseScale_pos P
  have htop := alignedEnvelopeBaseScale_ne_top P
  have hcancel : (alignedEnvelopeBaseScale P)⁻¹ * alignedEnvelopeBaseScale P = 1 :=
    ENNReal.inv_mul_cancel hpos.ne' htop
  calc
    affineAlignedFrozenHaarFactor P *
        (H * ENNReal.ofReal prior.normalizingConstant) =
        affineAlignedFrozenHaarFactor P * H *
          ENNReal.ofReal prior.normalizingConstant := by ac_rfl
    _ = (affineAlignedFrozenHaarFactor P * H *
          ENNReal.ofReal prior.normalizingConstant) *
          ((alignedEnvelopeBaseScale P)⁻¹ * alignedEnvelopeBaseScale P) := by
      rw [hcancel, mul_one]
    _ = (affineAlignedLiveEnvelopeConstant P prior H *
          (alignedEnvelopeBaseScale P)⁻¹) *
          alignedEnvelopeBaseScale P := by
      unfold affineAlignedLiveEnvelopeConstant
      ac_rfl

/-- The determinant envelope and base factor are measurable on the exact
dependent normal/tangent spaces. -/
theorem affineAligned_liveEnvelope_measurable
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (H : ℝ≥0∞) :
    Measurable (affineAlignedLiveNormalEnvelope P prior H) ∧
      Measurable (affineAlignedLiveBaseWeight P) := by
  constructor <;> exact measurable_const

/-- The literal projected normal window gives a finite integral bound for the
constant determinant envelope. -/
theorem lintegral_affineAlignedLiveNormalEnvelope_alignedNormalWindow_le
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (H : ℝ≥0∞) :
    (∫⁻ a in alignedNormalWindow P,
      affineAlignedLiveNormalEnvelope P prior H a ∂volume) ≤
        (affineAlignedLiveEnvelopeConstant P prior H *
          (alignedEnvelopeBaseScale P)⁻¹) * alignedNormalIntegralConstant P := by
  change (∫⁻ _a in alignedNormalWindow P,
    affineAlignedLiveEnvelopeConstant P prior H *
      (alignedEnvelopeBaseScale P)⁻¹ ∂volume) ≤ _
  rw [setLIntegral_const]
  apply mul_le_mul_left'
  exact measure_mono (alignedNormalWindow_subset_boundingBall P)

/-- Finiteness of the resulting normal constant under the exact finite
determinant-bound hypothesis. -/
theorem affineAlignedLiveNormalIntegralConstant_ne_top
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (H : ℝ≥0∞) (hH : H ≠ ⊤) :
    (affineAlignedLiveEnvelopeConstant P prior H *
      (alignedEnvelopeBaseScale P)⁻¹) * alignedNormalIntegralConstant P ≠ ⊤ := by
  apply ENNReal.mul_ne_top
  · apply ENNReal.mul_ne_top
    · unfold affineAlignedLiveEnvelopeConstant affineAlignedFrozenHaarFactor
      apply ENNReal.mul_ne_top
      · apply ENNReal.mul_ne_top
        · exact ENNReal.coe_ne_top
        · exact hH
      · exact ENNReal.ofReal_ne_top
    · exact ENNReal.inv_ne_top.mpr (alignedEnvelopeBaseScale_pos P).ne'
  · exact (alignedNormalIntegralConstant_lt_top P).ne

end
end VPSP.G2_2AffineAlignedLiveDensityDeterminantEnvelope20260924

#print axioms VPSP.G2_2AffineAlignedLiveDensityDeterminantEnvelope20260924.affineAlignedLiveInverseCOVDensity_le_determinant_mul_prior
#print axioms VPSP.G2_2AffineAlignedLiveDensityDeterminantEnvelope20260924.frozenHaarPulled_affineAlignedLiveDensity_le
#print axioms VPSP.G2_2AffineAlignedLiveDensityDeterminantEnvelope20260924.affineAligned_liveDensity_productEnvelope_of_determinantBound
#print axioms VPSP.G2_2AffineAlignedLiveDensityDeterminantEnvelope20260924.lintegral_affineAlignedLiveNormalEnvelope_alignedNormalWindow_le
#print axioms VPSP.G2_2AffineAlignedLiveDensityDeterminantEnvelope20260924.affineAlignedLiveNormalIntegralConstant_ne_top
