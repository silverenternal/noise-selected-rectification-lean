import Research.NoiseSelectedRectification.N1AffineTranslatedRawLiveSelectedBridge20260924

/-!
# Scalar and normalizer middleware for the affine live-density bridge

On one literal aligned physical cell, the aligned physical numerator is the
explicit translated raw weight times an exact pointwise correction.  A
constant correction transports through the already supplied same-cell COV,
and disappears after normalization.  Constancy itself remains a separate
analytic obligation.
-/

namespace VPSP.N1AffineLiveScalarNormalizerMiddleware20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineCoupledNormalEnvelope20260923
open VPSP.G2_2AffineCertifiedNormalTubeChargeClosure20260924
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924
open VPSP.N1AffineExplicitFibrewiseLocalMass20260924
open VPSP.N1AffineTranslatedRawLiveSelectedBridge20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The explicit physical weight has no zero at which a scalar correction
could lose information. -/
theorem affineExplicitFibrewisePhysicalWeight_pos
    (q : affineSheetPlaneStratum ()) (z : Plane) :
    0 < affineExplicitFibrewisePhysicalWeight q z := by
  unfold affineExplicitFibrewisePhysicalWeight affineCoupledDensity
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

theorem affineExplicitFibrewisePhysicalWeight_ne_top
    (q : affineSheetPlaneStratum ()) (z : Plane) :
    affineExplicitFibrewisePhysicalWeight q z ≠ ∞ := by
  unfold affineExplicitFibrewisePhysicalWeight affineCoupledDensity
  exact ENNReal.ofReal_ne_top

/-- The exact Radon--Nikodym-style scalar needed to turn the explicit weight
into the aligned physical numerator at the identical point. -/
def affineAlignedPhysicalCorrection
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (z : Plane) : ℝ≥0∞ :=
  affineAlignedPhysicalWeight P prior epsilon z /
    affineExplicitFibrewisePhysicalWeight
      (affineAnchoredStratumCenter P.R.A 0) z

/-- The correction gives an unconditional pointwise factorization.  The
positivity and finiteness of the denominator are what make it exact. -/
theorem affineAlignedPhysicalCorrection_mul_explicit
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (z : Plane) :
    affineAlignedPhysicalCorrection P prior epsilon z *
        affineExplicitFibrewisePhysicalWeight
          (affineAnchoredStratumCenter P.R.A 0) z =
      affineAlignedPhysicalWeight P prior epsilon z := by
  unfold affineAlignedPhysicalCorrection
  exact ENNReal.div_mul_cancel
    (affineExplicitFibrewisePhysicalWeight_pos
      (affineAnchoredStratumCenter P.R.A 0) z).ne'
    (affineExplicitFibrewisePhysicalWeight_ne_top
      (affineAnchoredStratumCenter P.R.A 0) z)

/-- On the literal cell, a constant correction is exactly a constant
proportionality statement for the two physical weights. -/
theorem correction_eq_constant_iff_aligned_eq_constant_mul_explicit
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (c : ℝ≥0∞) (z : Plane) :
    affineAlignedPhysicalCorrection P prior epsilon z = c ↔
      affineAlignedPhysicalWeight P prior epsilon z =
        c * affineExplicitFibrewisePhysicalWeight
          (affineAnchoredStratumCenter P.R.A 0) z := by
  constructor
  · intro h
    rw [← affineAlignedPhysicalCorrection_mul_explicit P prior epsilon z, h]
  · intro h
    unfold affineAlignedPhysicalCorrection
    rw [h]
    exact ENNReal.mul_div_cancel_right
      (affineExplicitFibrewisePhysicalWeight_pos
        (affineAnchoredStratumCenter P.R.A 0) z).ne'
      (affineExplicitFibrewisePhysicalWeight_ne_top
        (affineAnchoredStratumCenter P.R.A 0) z)

/-- The unconditional variable correction also passes through the literal
same-cell integral.  Thus constancy, rather than factorization, is the only
remaining scalar issue. -/
theorem lintegral_correction_mul_explicit_eq_alignedPhysicalWeight
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    (∫⁻ z in P.cell,
      affineAlignedPhysicalCorrection P prior epsilon z *
        affineExplicitFibrewisePhysicalWeight
          (affineAnchoredStratumCenter P.R.A 0) z ∂volume) =
      ∫⁻ z in P.cell, affineAlignedPhysicalWeight P prior epsilon z ∂volume := by
  apply setLIntegral_congr_fun P.cell_measurable
  intro z _hz
  exact affineAlignedPhysicalCorrection_mul_explicit P prior epsilon z

/-- Cellwise constancy of the correction is equivalent to cellwise constant
proportionality of the two literal physical weights. -/
theorem correction_constant_on_cell_iff
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (c : ℝ≥0∞) :
    (∀ z ∈ P.cell, affineAlignedPhysicalCorrection P prior epsilon z = c) ↔
      ∀ z ∈ P.cell, affineAlignedPhysicalWeight P prior epsilon z =
        c * affineExplicitFibrewisePhysicalWeight
          (affineAnchoredStratumCenter P.R.A 0) z := by
  constructor <;> intro h z hz
  · exact (correction_eq_constant_iff_aligned_eq_constant_mul_explicit
      P prior epsilon c z).mp (h z hz)
  · exact (correction_eq_constant_iff_aligned_eq_constant_mul_explicit
      P prior epsilon c z).mpr (h z hz)

/-- A constant same-cell proportionality pulls out of the physical
lintegral. -/
theorem lintegral_alignedPhysicalWeight_eq_constant_mul_explicit
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (c : ℝ≥0∞)
    (hconstant : ∀ z ∈ P.cell,
      affineAlignedPhysicalCorrection P prior epsilon z = c) :
    (∫⁻ z in P.cell, affineAlignedPhysicalWeight P prior epsilon z ∂volume) =
      c * ∫⁻ z in P.cell,
        affineExplicitFibrewisePhysicalWeight
          (affineAnchoredStratumCenter P.R.A 0) z ∂volume := by
  calc
    (∫⁻ z in P.cell, affineAlignedPhysicalWeight P prior epsilon z ∂volume) =
        ∫⁻ z in P.cell, c * affineExplicitFibrewisePhysicalWeight
          (affineAnchoredStratumCenter P.R.A 0) z ∂volume := by
      apply setLIntegral_congr_fun P.cell_measurable
      intro z hz
      rw [← (correction_eq_constant_iff_aligned_eq_constant_mul_explicit
        P prior epsilon c z)]
      exact hconstant z hz
    _ = c * ∫⁻ z in P.cell,
        affineExplicitFibrewisePhysicalWeight
          (affineAnchoredStratumCenter P.R.A 0) z ∂volume := by
      rw [lintegral_const_mul _
        (measurable_affineExplicitFibrewisePhysicalWeight
          (affineAnchoredStratumCenter P.R.A 0))]

/-- The same constant is the only scalar left after the already proved
physical-to-live-selected COV. -/
theorem lintegral_liveSelected_eq_constant_mul_explicit
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (c : ℝ≥0∞)
    (hCOV :
      (∫⁻ z in P.cell, affineAlignedPhysicalWeight P prior epsilon z ∂volume) =
        ∫⁻ p in affineAlignedSelectedProductCell P,
          affineAlignedLiveSelectedProductWeight P prior epsilon p ∂
            ((volume : Measure (SourceNormal affineSheetNSRSSkeleton
              (P.R.A.allocation.anchored.center 0 : Plane))).prod volume))
    (hconstant : ∀ z ∈ P.cell,
      affineAlignedPhysicalCorrection P prior epsilon z = c) :
    (∫⁻ p in affineAlignedSelectedProductCell P,
      affineAlignedLiveSelectedProductWeight P prior epsilon p ∂
        ((volume : Measure (SourceNormal affineSheetNSRSSkeleton
          (P.R.A.allocation.anchored.center 0 : Plane))).prod volume)) =
      c * ∫⁻ z in P.cell,
        affineExplicitFibrewisePhysicalWeight
          (affineAnchoredStratumCenter P.R.A 0) z ∂volume := by
  rw [← hCOV]
  exact lintegral_alignedPhysicalWeight_eq_constant_mul_explicit
    P prior epsilon c hconstant

/-- Any nonzero finite constant discrepancy disappears after normalizing by
the two literal same-cell masses. -/
theorem normalized_alignedPhysicalWeight_eq_normalized_explicit_of_constant
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (c : ℝ≥0∞)
    (hc0 : c ≠ 0) (hctop : c ≠ ∞)
    (hconstant : ∀ z ∈ P.cell,
      affineAlignedPhysicalCorrection P prior epsilon z = c)
    {z : Plane} (hz : z ∈ P.cell) :
    affineAlignedPhysicalWeight P prior epsilon z /
        (∫⁻ y in P.cell, affineAlignedPhysicalWeight P prior epsilon y ∂volume) =
      affineExplicitFibrewisePhysicalWeight
          (affineAnchoredStratumCenter P.R.A 0) z /
        (∫⁻ y in P.cell,
          affineExplicitFibrewisePhysicalWeight
            (affineAnchoredStratumCenter P.R.A 0) y ∂volume) := by
  rw [(correction_eq_constant_iff_aligned_eq_constant_mul_explicit
    P prior epsilon c z).mp (hconstant z hz)]
  rw [lintegral_alignedPhysicalWeight_eq_constant_mul_explicit
    P prior epsilon c hconstant]
  exact ENNReal.mul_div_mul_left _ _ hc0 hctop

end
end VPSP.N1AffineLiveScalarNormalizerMiddleware20260924

#print axioms VPSP.N1AffineLiveScalarNormalizerMiddleware20260924.affineAlignedPhysicalCorrection_mul_explicit
#print axioms VPSP.N1AffineLiveScalarNormalizerMiddleware20260924.correction_eq_constant_iff_aligned_eq_constant_mul_explicit
#print axioms VPSP.N1AffineLiveScalarNormalizerMiddleware20260924.lintegral_correction_mul_explicit_eq_alignedPhysicalWeight
#print axioms VPSP.N1AffineLiveScalarNormalizerMiddleware20260924.correction_constant_on_cell_iff
#print axioms VPSP.N1AffineLiveScalarNormalizerMiddleware20260924.lintegral_liveSelected_eq_constant_mul_explicit
#print axioms VPSP.N1AffineLiveScalarNormalizerMiddleware20260924.normalized_alignedPhysicalWeight_eq_normalized_explicit_of_constant
