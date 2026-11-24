import Research.NoiseSelectedRectification.N1AffineC1LivePositiveMassComposition20260924
import Research.NoiseSelectedRectification.N1AffineCorrectedExplicitCellMassFiniteness20260924
import Research.NoiseSelectedRectification.N1AffineNormalizeMeasureProbabilityMiddleware20260924
import Research.NoiseSelectedRectification.N1AffinePhysicalToSelectedProductMeasurability20260924

/-!
# Same-witness affine C1 live probability-COV composition

On the one half-radius refined C1 cell carrying the measurable-subset COV,
physical integrability gives finite corrected mass while the open-cell
argument gives positive corrected mass.  The exact unnormalized COV transfers
both certificates to the live selected measure.  The project's literal
algebraic normalizations are consequently probability measures, joined by the
same exact selected-map pushforward identity.
-/

namespace VPSP.N1AffineC1LiveProbabilityCOVComposition20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineC1AlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineC1AlignedIntegrabilityMiddleware20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineLiveMeasureCOVSubsetInterface20260924
open VPSP.N1AffinePhysicalToSelectedProductMeasurability20260924
open VPSP.N1AffineC1LivePositiveMassComposition20260924
open VPSP.N1AffineCorrectedExplicitCellMassFiniteness20260924
open VPSP.N1AffineNormalizeMeasureProbabilityMiddleware20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- One literal half-radius refinement simultaneously carries exact subset
COV, positive finite corrected/live masses, probability normalizations, and
the normalized selected-map pushforward identity. -/
theorem AffineC1AlignedFirstNormalTubeCell.exists_halfRadius_liveProbabilityCOV
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (Q : AffineC1AlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ Q' : AffineC1AlignedFirstNormalTubeCell q hnonescape,
      Q'.P.R = Q.P.R ∧
      Q'.P.squareRadius = Q.P.squareRadius / 2 ∧
      Q'.P.cell ⊆ Q.P.cell ∧
      HasAffineAlignedMeasurableSubsetCOV Q'.P prior epsilon ∧
      0 < affineCorrectedExplicitCellMeasure Q'.P prior epsilon Set.univ ∧
      affineCorrectedExplicitCellMeasure Q'.P prior epsilon Set.univ ≠ ∞ ∧
      0 < affineLiveSelectedCellMeasure Q'.P prior epsilon Set.univ ∧
      affineLiveSelectedCellMeasure Q'.P prior epsilon Set.univ ≠ ∞ ∧
      IsProbabilityMeasure (affineNormalizeMeasure
        (affineCorrectedExplicitCellMeasure Q'.P prior epsilon)) ∧
      IsProbabilityMeasure (affineNormalizeMeasure
        (affineLiveSelectedCellMeasure Q'.P prior epsilon)) ∧
      Measure.map (affineAlignedPhysicalToSelectedProduct Q'.P)
          (affineNormalizeMeasure
            (affineCorrectedExplicitCellMeasure Q'.P prior epsilon)) =
        affineNormalizeMeasure
          (affineLiveSelectedCellMeasure Q'.P prior epsilon) := by
  obtain ⟨Q', hR, hradius, hcell, hsubset, _hnormalized,
      hcorrectedPos, hlivePos⟩ :=
    AffineC1AlignedFirstNormalTubeCell.exists_halfRadius_liveNormalizedMeasureCOV_pos
      Q prior hepsilon
  have hphysical :=
    AffineC1AlignedFirstNormalTubeCell.integrableOn_physicalGaussianLikelihood
      Q' prior epsilon hepsilon
  have hcorrectedFiniteLt :=
    affineCorrectedExplicitCellMeasure_univ_lt_top_of_integrableOn
      Q'.P prior epsilon hphysical
  have hcorrectedFinite :
      affineCorrectedExplicitCellMeasure Q'.P prior epsilon Set.univ ≠ ∞ :=
    hcorrectedFiniteLt.ne
  have hmapMeasurable :=
    measurable_affineAlignedPhysicalToSelectedProduct Q'.P
  have hmeasureCOV :
      Measure.map (affineAlignedPhysicalToSelectedProduct Q'.P)
          (affineCorrectedExplicitCellMeasure Q'.P prior epsilon) =
        affineLiveSelectedCellMeasure Q'.P prior epsilon :=
    (hasAffineAlignedMeasurableSubsetCOV_iff_map_eq
      Q'.P prior epsilon hmapMeasurable).mp hsubset
  have hliveFinite :
      affineLiveSelectedCellMeasure Q'.P prior epsilon Set.univ ≠ ∞ := by
    rw [← hsubset.total_mass]
    exact hcorrectedFinite
  have hprobability := affineNormalizeMeasure_probability_COV_package
    (affineAlignedPhysicalToSelectedProduct Q'.P)
    (affineCorrectedExplicitCellMeasure Q'.P prior epsilon)
    (affineLiveSelectedCellMeasure Q'.P prior epsilon)
    hmapMeasurable hmeasureCOV hcorrectedPos hcorrectedFinite
  exact ⟨Q', hR, hradius, hcell, hsubset, hcorrectedPos,
    hcorrectedFinite, hlivePos, hliveFinite, hprobability.1,
    hprobability.2.1, hprobability.2.2⟩

end
end VPSP.N1AffineC1LiveProbabilityCOVComposition20260924

#print axioms VPSP.N1AffineC1LiveProbabilityCOVComposition20260924.AffineC1AlignedFirstNormalTubeCell.exists_halfRadius_liveProbabilityCOV
