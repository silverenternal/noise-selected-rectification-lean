import Research.NoiseSelectedRectification.N1AffineVariableCorrectionNormalizedTransport20260924

/-!
# Finiteness of the corrected explicit aligned-cell mass

The real physical Gaussian-likelihood integrability premise used by the live
inverse-COV theorem already implies finiteness of the corresponding ENNReal
mass on the same aligned cell.  The pointwise correction identity then
transfers this fact to the corrected explicit cell measure without changing
the cell, density, reference measure, centre, prior, or noise parameter.

No positivity claim is made here.
-/

namespace VPSP.N1AffineCorrectedExplicitCellMassFiniteness20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- Real `IntegrableOn` of the literal physical Gaussian likelihood on
`P.cell` gives finiteness of its unchanged `ofReal` set-lintegral. -/
theorem lintegral_affineAlignedPhysicalWeight_lt_top_of_integrableOn
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hphysical_int : IntegrableOn (fun z =>
      (prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight z) *
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z)
      P.cell volume) :
    (∫⁻ z in P.cell, affineAlignedPhysicalWeight P prior epsilon z ∂volume) < ∞ := by
  let f : Plane → ℝ := fun z =>
    (prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight z) *
      residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
  have hf_nonneg : 0 ≤ᵐ[(volume : Measure Plane).restrict P.cell] f :=
    Filter.Eventually.of_forall fun z => by
      dsimp only [f]
      exact mul_nonneg
        (mul_nonneg prior.normalizingConstant_pos.le
          (by
            unfold NSRSFibreSkeleton.gaussianWeight
            exact Real.exp_nonneg _))
        (by
          unfold residualGaussianLikelihood
          exact Real.exp_nonneg _)
  have hf_finite :
      (∫⁻ z, ENNReal.ofReal (f z) ∂
        ((volume : Measure Plane).restrict P.cell)) < ∞ :=
    (hasFiniteIntegral_iff_ofReal hf_nonneg).mp hphysical_int.hasFiniteIntegral
  simpa only [f, affineAlignedPhysicalWeight] using hf_finite

/-- The aligned physical numerator measure on the exact cell has finite total
mass. -/
theorem affineAlignedPhysicalCellMeasure_univ_lt_top_of_integrableOn
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hphysical_int : IntegrableOn (fun z =>
      (prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight z) *
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z)
      P.cell volume) :
    (((volume : Measure Plane).restrict P.cell).withDensity
      (affineAlignedPhysicalWeight P prior epsilon)) Set.univ < ∞ := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_affineAlignedPhysicalWeight_lt_top_of_integrableOn
    P prior epsilon hphysical_int

/-- The corrected explicit measure is the same aligned physical numerator
measure, so its total mass is finite under the identical integrability input. -/
theorem affineCorrectedExplicitCellMeasure_univ_lt_top_of_integrableOn
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hphysical_int : IntegrableOn (fun z =>
      (prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight z) *
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z)
      P.cell volume) :
    affineCorrectedExplicitCellMeasure P prior epsilon Set.univ < ∞ := by
  rw [affineCorrectedExplicitCellMeasure_eq_alignedPhysical]
  exact affineAlignedPhysicalCellMeasure_univ_lt_top_of_integrableOn
    P prior epsilon hphysical_int

/-- Typeclass packaging of the same finite-total-mass result. -/
theorem affineCorrectedExplicitCellMeasure_isFinite_of_integrableOn
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hphysical_int : IntegrableOn (fun z =>
      (prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight z) *
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z)
      P.cell volume) :
    IsFiniteMeasure (affineCorrectedExplicitCellMeasure P prior epsilon) :=
  ⟨affineCorrectedExplicitCellMeasure_univ_lt_top_of_integrableOn
    P prior epsilon hphysical_int⟩

end
end VPSP.N1AffineCorrectedExplicitCellMassFiniteness20260924

#print axioms VPSP.N1AffineCorrectedExplicitCellMassFiniteness20260924.lintegral_affineAlignedPhysicalWeight_lt_top_of_integrableOn
#print axioms VPSP.N1AffineCorrectedExplicitCellMassFiniteness20260924.affineCorrectedExplicitCellMeasure_univ_lt_top_of_integrableOn
#print axioms VPSP.N1AffineCorrectedExplicitCellMassFiniteness20260924.affineCorrectedExplicitCellMeasure_isFinite_of_integrableOn
