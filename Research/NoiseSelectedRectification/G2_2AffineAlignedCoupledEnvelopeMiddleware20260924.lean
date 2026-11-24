import Research.NoiseSelectedRectification.G2_2AffineAlignedFirstNormalTubeCell20260924
import Research.NoiseSelectedRectification.G2_2AffineCoupledNormalEnvelope20260923

/-!
# Coupled-envelope middleware on the aligned affine cell

This module transports the existing scalar coupled-Gaussian envelope to the
literal dependent normal/tangent spaces used by an
`AffineAlignedFirstNormalTubeCell`.  It retains the genuinely missing premise:
the live frozen-Haar pulled density must be dominated by that coupled density
on the exact consumer domain.  No raw/global seed is identified with the live
selected inverse-COV density.
-/

namespace VPSP.G2_2AffineAlignedCoupledEnvelopeMiddleware20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSCylindricalNormalDomain
open VPSP.P2NSRSCanonicalSliceCharge
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineCommonWindowRetainedAllocation20260924
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineSameCrossImageAreaCertificate20260924
open VPSP.G2_2AffineCoupledNormalEnvelope20260923
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P1ProjectedDerivativeRankChart

noncomputable section

set_option maxHeartbeats 800000

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane
abbrev Line := VPSP.G2_2AffineSheetSkeleton20260923.Line

/-- A positive finite rescaling of the exact retained floor coefficient. -/
def alignedEnvelopeBaseScale
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) : ℝ≥0∞ :=
  min (P.R.c 0) 1

/-- The scalar Gaussian normal envelope, rescaled so that the tangent factor
is bounded by the exact retained floor coefficient. -/
def affineAlignedNormalEnvelope
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    SourceNormal affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane) → ℝ≥0∞ :=
  fun a => (alignedEnvelopeBaseScale P)⁻¹ *
    affineNormalEnvelope (lineToScalar (a : Line))

/-- The tangent factor is the positive finite truncation of the exact retained
floor coefficient and is therefore bounded by that same coefficient. -/
def affineAlignedBaseWeight
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    SourceTangent affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane) → ℝ≥0∞ :=
  fun _ => alignedEnvelopeBaseScale P

/-- A measurable bounded normal window for the transported scalar envelope.
It is centred at zero in the literal selected normal subtype and uses the
same positive square radius stored by `P`. -/
def affineAlignedCoupledNormalWindow
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    Set (SourceNormal affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane)) :=
  Metric.ball 0 P.squareRadius

/-- The explicit finite normal bound paired with the coupled normal window. -/
def affineAlignedCoupledNormalConstant
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) : ℝ≥0∞ :=
  (alignedEnvelopeBaseScale P)⁻¹ * volume (affineAlignedCoupledNormalWindow P)

theorem alignedEnvelopeBaseScale_pos
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    0 < alignedEnvelopeBaseScale P := by
  rw [alignedEnvelopeBaseScale, lt_min_iff]
  exact ⟨P.R.c_pos 0, zero_lt_one⟩

theorem alignedEnvelopeBaseScale_ne_top
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    alignedEnvelopeBaseScale P ≠ ⊤ := by
  apply ne_top_of_le_ne_top ENNReal.one_ne_top
  exact min_le_right _ _

/-- The transported envelope and tangent weight are measurable on the exact
dependent subtype spaces used by the aligned consumer. -/
theorem affineAlignedEnvelope_measurable
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    Measurable (affineAlignedNormalEnvelope P) ∧
      Measurable (affineAlignedBaseWeight P) := by
  constructor
  · unfold affineAlignedNormalEnvelope affineNormalEnvelope
    have hline : Continuous lineToScalar := by
      unfold lineToScalar
      fun_prop
    fun_prop (disch := aesop)
  · unfold affineAlignedBaseWeight
    exact measurable_const

theorem measurableSet_affineAlignedCoupledNormalWindow
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    MeasurableSet (affineAlignedCoupledNormalWindow P) := by
  exact Metric.isOpen_ball.measurableSet

theorem affineAlignedNormalEnvelope_le_scaleInv
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    (a : SourceNormal affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane)) :
    affineAlignedNormalEnvelope P a ≤ (alignedEnvelopeBaseScale P)⁻¹ := by
  unfold affineAlignedNormalEnvelope
  simpa only [mul_one] using mul_le_mul_right
    (affineNormalEnvelope_le_one (lineToScalar (a : Line)))
    (alignedEnvelopeBaseScale P)⁻¹

/-- The scaled coupled envelope has a concrete finite-window integral bound.
This theorem concerns this module's zero-centred window and scaled scalar
envelope; it is not an identification with any independently defined centred
intrinsic envelope. -/
theorem lintegral_affineAlignedNormalEnvelope_coupledWindow_le
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    (∫⁻ a in affineAlignedCoupledNormalWindow P,
      affineAlignedNormalEnvelope P a ∂volume) ≤
        affineAlignedCoupledNormalConstant P := by
  calc
    (∫⁻ a in affineAlignedCoupledNormalWindow P,
      affineAlignedNormalEnvelope P a ∂volume) ≤
        ∫⁻ _a in affineAlignedCoupledNormalWindow P,
          (alignedEnvelopeBaseScale P)⁻¹ ∂volume := by
      apply setLIntegral_mono measurable_const
      intro a ha
      exact affineAlignedNormalEnvelope_le_scaleInv P a
    _ = affineAlignedCoupledNormalConstant P := by
      simp [affineAlignedCoupledNormalConstant]

theorem affineAlignedCoupledNormalConstant_ne_top
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    affineAlignedCoupledNormalConstant P ≠ ⊤ := by
  unfold affineAlignedCoupledNormalConstant
  apply ENNReal.mul_ne_top
  · exact ENNReal.inv_ne_top.mpr (alignedEnvelopeBaseScale_pos P).ne'
  · exact MeasureTheory.measure_ball_ne_top

/-- Square completion on the scalar model becomes a product envelope on the
literal selected normal/tangent subtype.  The only non-structural input is the
explicit domination of the live pulled density by the coupled model density
on the same domain. -/
theorem affineAligned_liveDensity_productEnvelope
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    (rho : Plane → ℝ≥0∞)
    (normalWindow : Set (SourceNormal affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane)))
    (hlive : ∀ p ∈ normalWindow ×ˢ
      canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (P.R.A.allocation.anchored.center 0 : Plane) P.cell,
      frozenHaarPulledProductDensity
        (euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (P.R.A.allocation.anchored.center 0 : Plane)) rho p ≤
        affineCoupledDensity (lineToScalar (p.1 : Line))
          (planeToPair (p.2 : Plane)).1) :
    ∀ p ∈ normalWindow ×ˢ
      canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (P.R.A.allocation.anchored.center 0 : Plane) P.cell,
      frozenHaarPulledProductDensity
        (euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (P.R.A.allocation.anchored.center 0 : Plane)) rho p ≤
        affineAlignedNormalEnvelope P p.1 * affineAlignedBaseWeight P p.2 := by
  intro p hp
  apply (hlive p hp).trans
  apply (affineCoupledDensity_le_product_envelope
    (lineToScalar (p.1 : Line)) (planeToPair (p.2 : Plane)).1).trans_eq
  unfold affineAlignedNormalEnvelope affineAlignedBaseWeight affineBaseWeight
  rw [mul_one]
  have hpos := alignedEnvelopeBaseScale_pos P
  have htop := alignedEnvelopeBaseScale_ne_top P
  calc
    affineNormalEnvelope (lineToScalar (p.1 : Line)) =
        affineNormalEnvelope (lineToScalar (p.1 : Line)) *
          ((alignedEnvelopeBaseScale P)⁻¹ * alignedEnvelopeBaseScale P) := by
      rw [ENNReal.inv_mul_cancel hpos.ne' htop, mul_one]
    _ = ((alignedEnvelopeBaseScale P)⁻¹ *
          affineNormalEnvelope (lineToScalar (p.1 : Line))) *
          alignedEnvelopeBaseScale P := by ac_rfl

/-- The transported tangent weight satisfies the exact pointwise coefficient
bound expected by the aligned slice-charge consumer. -/
theorem affineAlignedBaseWeight_le_retainedCoeff
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    ∀ t ∈ affineBaseFootprint P.R.A P.cell 0,
      affineAlignedBaseWeight P t ≤ P.R.c 0 := by
  intro t ht
  exact min_le_left _ _

/-- One packaged producer with exactly the four fields consumed by the aligned
normal-tube theorem: pointwise envelope, both measurability facts, and the
same-cell retained-coefficient bound. -/
theorem affineAligned_coupledEnvelope_certificate
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    (rho : Plane → ℝ≥0∞)
    (normalWindow : Set (SourceNormal affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane)))
    (hlive : ∀ p ∈ normalWindow ×ˢ
      canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (P.R.A.allocation.anchored.center 0 : Plane) P.cell,
      frozenHaarPulledProductDensity
        (euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (P.R.A.allocation.anchored.center 0 : Plane)) rho p ≤
        affineCoupledDensity (lineToScalar (p.1 : Line))
          (planeToPair (p.2 : Plane)).1) :
    (∀ p ∈ normalWindow ×ˢ
      canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (P.R.A.allocation.anchored.center 0 : Plane) P.cell,
      frozenHaarPulledProductDensity
        (euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (P.R.A.allocation.anchored.center 0 : Plane)) rho p ≤
        affineAlignedNormalEnvelope P p.1 * affineAlignedBaseWeight P p.2) ∧
    Measurable (affineAlignedNormalEnvelope P) ∧
    Measurable (affineAlignedBaseWeight P) ∧
    (∀ t ∈ affineBaseFootprint P.R.A P.cell 0,
      affineAlignedBaseWeight P t ≤ P.R.c 0) := by
  refine ⟨affineAligned_liveDensity_productEnvelope P rho normalWindow hlive, ?_⟩
  exact ⟨(affineAlignedEnvelope_measurable P).1,
    (affineAlignedEnvelope_measurable P).2,
    affineAlignedBaseWeight_le_retainedCoeff P⟩

end
end VPSP.G2_2AffineAlignedCoupledEnvelopeMiddleware20260924

#print axioms VPSP.G2_2AffineAlignedCoupledEnvelopeMiddleware20260924.affineAligned_liveDensity_productEnvelope
#print axioms VPSP.G2_2AffineAlignedCoupledEnvelopeMiddleware20260924.affineAligned_coupledEnvelope_certificate
#print axioms VPSP.G2_2AffineAlignedCoupledEnvelopeMiddleware20260924.lintegral_affineAlignedNormalEnvelope_coupledWindow_le
#print axioms VPSP.G2_2AffineAlignedCoupledEnvelopeMiddleware20260924.affineAlignedCoupledNormalConstant_ne_top
