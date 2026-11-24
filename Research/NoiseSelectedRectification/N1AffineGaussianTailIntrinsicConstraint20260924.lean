import Research.NoiseSelectedRectification.N1AffineNormalizedIntrinsicCylinderBudget20260924

/-!
# Gaussian complement constraint and positivity of the affine intrinsic charge

The normalized explicit affine law has the exact standard-Gaussian first
coordinate marginal.  Its literal fixed-centre cylinder is already bounded
above by the zero-fibre intrinsic charge.  Taking complements reverses the
inequality: if that intrinsic budget is small, the standard-Gaussian mass
outside the same normal window must be correspondingly large.

At radius one the Gaussian window has strictly positive mass.  The cylinder
bound therefore forces the literal zero-fibre intrinsic measure to be
strictly positive for every intrinsic scale index.  This conclusion uses no
live selected inverse-COV identification.
-/

namespace VPSP.N1AffineGaussianTailIntrinsicConstraint20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCountableOwnershipCover VPSP.P2NSRSIntrinsicGqBudget
open VPSP.P2NSRSCanonicalSliceCharge
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.N1AffineUniformNormalConstant20260924
open VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924
open VPSP.N1AffineExplicitPhysicalNormalizer20260924
open VPSP.N1AffineExplicitFirstCoordinateGaussianMarginal20260924
open VPSP.N1AffineNormalizedIntrinsicCylinderBudget20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

theorem affineFirstCoordinateGaussianDensity_pos (a : ℝ) :
    0 < affineFirstCoordinateGaussianDensity a := by
  unfold affineFirstCoordinateGaussianDensity
    affineFirstCoordinateGaussianFactor
  apply ENNReal.div_pos
  · exact (ENNReal.mul_pos
      (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))
      (ne_of_gt (ENNReal.ofReal_pos.mpr
        (Real.sqrt_pos.2 (by positivity : 0 < Real.pi / 2))))).ne'
  · exact ENNReal.ofReal_ne_top

/-- The complement of the same literal physical cylinder has exactly the
standard-Gaussian complement mass. -/
theorem affineExplicitNormalizedPhysicalMeasure_fullCylinder_compl_eq_gaussianTail
    (qPhysical : affineSheetPlaneStratum ()) (R : ℝ) :
    affineExplicitNormalizedPhysicalMeasure qPhysical
        (affineExplicitProductChart qPhysical ⁻¹'
          (affineUniformNormalWindow R ×ˢ (Set.univ : Set ℝ)))ᶜ =
      ∫⁻ a in (affineUniformNormalWindow R)ᶜ,
        affineFirstCoordinateGaussianDensity a ∂volume := by
  have hset :
      (affineExplicitProductChart qPhysical ⁻¹'
        (affineUniformNormalWindow R ×ˢ (Set.univ : Set ℝ)))ᶜ =
        affineExplicitFirstCoordinateEvent qPhysical
          (affineUniformNormalWindow R)ᶜ := by
    ext z
    simp only [affineExplicitFirstCoordinateEvent, Set.mem_compl_iff,
      Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
  have hwindow : MeasurableSet (affineUniformNormalWindow R) := by
    simpa only [affineUniformNormalWindow] using
      (measurableSet_Icc : MeasurableSet (Set.Icc (-R) R))
  rw [hset]
  exact affineExplicitNormalizedPhysicalMeasure_firstCoordinateEvent
    qPhysical hwindow.compl

/-- Quantitative Gaussian-tail constraint.  This is the valid complement
direction furnished by the cylinder upper bound: `1 - intrinsicBudget` is a
lower bound for the standard-Gaussian mass outside the same window. -/
theorem one_sub_intrinsicBudget_le_gaussianTail
    (qIntrinsic : ℕ)
    (qPhysical : affineSheetPlaneStratum ()) (R : ℝ) (hR : 0 ≤ R)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    1 - (affineUniformNormalDeterminantConstant R *
        intrinsicMeasure qIntrinsic affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
          affineSheetNSRSSkeleton.zeroFibre) /
        ENNReal.ofReal Real.pi ≤
      ∫⁻ a in (affineUniformNormalWindow R)ᶜ,
        affineFirstCoordinateGaussianDensity a ∂volume := by
  let μ := affineExplicitNormalizedPhysicalMeasure qPhysical
  let S := affineExplicitProductChart qPhysical ⁻¹'
    (affineUniformNormalWindow R ×ˢ (Set.univ : Set ℝ))
  let B := (affineUniformNormalDeterminantConstant R *
      intrinsicMeasure qIntrinsic affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
        affineSheetNSRSSkeleton.zeroFibre) /
      ENNReal.ofReal Real.pi
  letI : IsProbabilityMeasure μ :=
    affineExplicitNormalizedPhysicalMeasure_isProbability qPhysical
  have hwindow : MeasurableSet (affineUniformNormalWindow R) := by
    simpa only [affineUniformNormalWindow] using
      (measurableSet_Icc : MeasurableSet (Set.Icc (-R) R))
  have hS : MeasurableSet S := by
    exact (hwindow.prod MeasurableSet.univ).preimage
      (continuous_affineExplicitProductChart qPhysical).measurable
  have hbound : μ S ≤ B := by
    exact affineExplicitNormalizedPhysicalMeasure_fullCylinder_le_intrinsic
      qIntrinsic qPhysical R hR A hnonescape hne
  have hcompl : 1 - B ≤ μ Sᶜ := by
    rw [prob_compl_eq_one_sub hS]
    exact tsub_le_tsub_left hbound 1
  simpa only [μ, S, B,
    affineExplicitNormalizedPhysicalMeasure_fullCylinder_compl_eq_gaussianTail]
    using hcompl

/-- The standard-Gaussian mass in the unit normal window is nonzero. -/
theorem lintegral_affineFirstCoordinateGaussianDensity_unitWindow_pos :
    0 < ∫⁻ a in affineUniformNormalWindow 1,
      affineFirstCoordinateGaussianDensity a ∂volume := by
  rw [lintegral_pos_iff_support]
  · have hsupp : Function.support affineFirstCoordinateGaussianDensity =
        (Set.univ : Set ℝ) := by
      exact Set.eq_univ_of_forall fun a =>
        ne_of_gt (affineFirstCoordinateGaussianDensity_pos a)
    rw [hsupp]
    simp [affineUniformNormalWindow, Real.volume_Icc]
  · exact measurable_affineFirstCoordinateGaussianDensity

/-- Every affine closed-grid intrinsic scale gives strictly positive mass to
the literal zero fibre.  The proof uses the positive unit-window Gaussian
probability and the already checked normalized cylinder bound. -/
theorem intrinsicMeasure_affineSheet_zeroFibre_pos
    (qIntrinsic : ℕ)
    (qPhysical : affineSheetPlaneStratum ())
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    0 < intrinsicMeasure qIntrinsic affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
      affineSheetNSRSSkeleton.zeroFibre := by
  rw [pos_iff_ne_zero]
  intro hzero
  have hbound := lintegral_standardGaussian_Icc_le_intrinsic
    qIntrinsic qPhysical 1 (by norm_num) A hnonescape hne
  rw [hzero] at hbound
  simp at hbound
  have hpos : 0 < ∫⁻ a in Set.Icc (-(1 : ℝ)) 1,
      affineFirstCoordinateGaussianDensity a ∂volume := by
    simpa only [affineUniformNormalWindow] using
      lintegral_affineFirstCoordinateGaussianDensity_unitWindow_pos
  rw [hbound] at hpos
  exact (lt_irrefl 0) hpos

end
end VPSP.N1AffineGaussianTailIntrinsicConstraint20260924

#print axioms VPSP.N1AffineGaussianTailIntrinsicConstraint20260924.affineExplicitNormalizedPhysicalMeasure_fullCylinder_compl_eq_gaussianTail
#print axioms VPSP.N1AffineGaussianTailIntrinsicConstraint20260924.one_sub_intrinsicBudget_le_gaussianTail
#print axioms VPSP.N1AffineGaussianTailIntrinsicConstraint20260924.intrinsicMeasure_affineSheet_zeroFibre_pos
