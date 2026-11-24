import Research.NoiseSelectedRectification.N2PeriodicDeterministicCOVOwnerCoverage20260927
import Research.NoiseSelectedRectification.N2PeriodicExplicitRarePosteriorRate20260927
import Research.NoiseSelectedRectification.P1EnergyGapPosteriorTail
import Research.NoiseSelectedRectification.N1PeriodicExplicitSheetOriginalAllocationCOVBridge20260927

/-! The explicit periodic allocation has matching deterministic COV sources
with asymptotically full mass under the actual normalized Gaussian posterior.
This is a replacement-atlas result and does not prove any inclusion into the
original least-grid canonical source union. -/

namespace VPSP.N2PeriodicReplacementMatchedPosteriorCoverage20260927

open Set MeasureTheory Filter Topology
open VPSP.N2PeriodicDeterministicCOVOwnerCoverage20260927
open VPSP.N2PeriodicExplicitPlaneAtlasBridge20260927
open VPSP.N2PeriodicExplicitCellwiseGaussianCoefficient20260927
open VPSP.N2PeriodicExplicitFullEvidenceSecondOrder20260927
open VPSP.N2PeriodicExplicitFullEvidenceSecondOrderPositivity20260927
open VPSP.N2PeriodicExplicitRarePosteriorRate20260927
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P1EnergyGapPosteriorTail
open VPSP.N1PeriodicExplicitNonlinearSheetCOV20260927
open VPSP.N2PeriodicExplicitIsolatedCOV20260927
open VPSP.N1PeriodicExplicitSheetOriginalAllocationCOVBridge20260927

noncomputable section

/-- The same explicit owner cell, intersected with its matching deterministic
replacement COV source. No canonical strict-IFT source is used. -/
def matchedReplacementCOVRegion : Set Plane :=
  ⋃ i : ℕ, periodicExplicitPlaneCell 0 i ∩
    periodicReplacementCOVSourceByOwner i

/-- Product-coordinate version of one matched explicit physical owner cell. -/
def matchedReplacementPairCell (i : ℕ) : Set (ℝ × ℝ) :=
  pairToPlane ⁻¹' (periodicExplicitPlaneCell 0 i ∩
    periodicReplacementCOVSourceByOwner i)

/-- The replacement chart associated with the same explicit owner index. -/
def replacementPairChart : ℕ → (ℝ × ℝ → ℝ × ℝ)
  | 0 => nonlinearSheetChart
  | _ + 1 => isolatedCOVChart

theorem matchedReplacementPairCell_measurable (i : ℕ) :
    MeasurableSet (matchedReplacementPairCell i) := by
  unfold matchedReplacementPairCell
  apply ((measurableSet_periodicExplicitPlaneCell 0 i).inter ?_).preimage
    measurableEmbedding_pairToPlane.measurable
  cases i with
  | zero =>
      exact nonlinearSheetSource_isOpen.measurableSet.preimage
        continuous_planeToPair.measurable
  | succ i =>
      exact isolatedCOVSource_isOpen.measurableSet.preimage
        continuous_planeToPair.measurable

/-- Every matched replacement owner cell has the exact square COV identity
under its own explicit chart, with the actual Fréchet determinant. The cell
is taken from the same explicit physical allocation used in the evidence
asymptotics and posterior. -/
theorem matchedReplacementPairCell_COV (i : ℕ) (g : ℝ × ℝ → ℝ) :
    ∫ w in replacementPairChart i '' matchedReplacementPairCell i, g w =
      ∫ z in matchedReplacementPairCell i,
        |(fderiv ℝ (replacementPairChart i) z).det| *
          g (replacementPairChart i z) := by
  cases i with
  | zero =>
      change ∫ w in nonlinearSheetChart '' matchedReplacementPairCell 0, g w =
        ∫ z in matchedReplacementPairCell 0,
          |(fderiv ℝ nonlinearSheetChart z).det| * g (nonlinearSheetChart z)
      apply nonlinearSheetChart_integralOn_image_eq _
        (matchedReplacementPairCell_measurable 0)
      intro z hz
      exact hz.2
  | succ i =>
      change ∫ w in isolatedCOVChart '' matchedReplacementPairCell (i + 1), g w =
        ∫ z in matchedReplacementPairCell (i + 1),
          |(fderiv ℝ isolatedCOVChart z).det| * g (isolatedCOVChart z)
      apply isolatedCOV_integralOn_image_eq _
        (matchedReplacementPairCell_measurable (i + 1))
      intro z hz
      exact hz.2

/-- The explicit owner cell and its matched chart cell have the same
physical product-coordinate integral. For the sheet, only its two null
boundary lines are removed; isolated owner boxes lie inside their chart
source pointwise. -/
theorem matchedReplacementPairCell_integral_eq_explicit_cell
    (i : ℕ) (g : ℝ × ℝ → ℝ) :
    (∫ z in matchedReplacementPairCell i, g z) =
      ∫ z in periodicTubeCell 0 i, g z := by
  cases i with
  | zero =>
      have hset : matchedReplacementPairCell 0 =
          periodicSheetTube ∩ nonlinearSheetSource := by
        ext z
        simp [matchedReplacementPairCell, periodicExplicitPlaneCell,
          periodicReplacementCOVSourceByOwner, planeToPair_pairToPlane,
          periodicTubeCell]
      rw [hset]
      have hae : (periodicSheetTube ∩ nonlinearSheetSource : Set (ℝ × ℝ))
          =ᵐ[(volume : Measure (ℝ × ℝ))] periodicSheetTube := by
        convert (ae_eq_refl periodicSheetTube).inter
          nonlinearSheetSource_ae_eq_periodicSheetTube using 1
        simp
      simpa [periodicTubeCell] using setIntegral_congr_set hae
  | succ i =>
      have hset : matchedReplacementPairCell (i + 1) =
          periodicIsolatedTube (periodicIsolatedIndex i) := by
        ext z
        simp [matchedReplacementPairCell, periodicExplicitPlaneCell,
          periodicReplacementCOVSourceByOwner, planeToPair_pairToPlane,
          periodicTubeCell, periodicIsolatedTube, isolatedCOVSource]
      simp [hset, periodicTubeCell]

/-- Gaussian likelihood mass computed on the matched replacement COV cell
in product coordinates, with the same Gaussian normalization as the actual
Plane prior. -/
def matchedReplacementGaussianCellMass (epsilon : ℝ) (i : ℕ) : ℝ :=
  standardGaussianNormalizingConstant 2 *
    ∫ z in matchedReplacementPairCell i,
      periodicPosteriorDensity epsilon z ∂volume

/-- The matched chart source loses no Gaussian likelihood mass from its
explicit owner cell: the isolated box inclusion is exact and the sheet loss
is Lebesgue-null. This is the accounting bridge to the existing first-order
same-allocation evidence coefficient. -/
theorem matchedReplacementGaussianCellMass_eq_explicit_cell
    (epsilon : ℝ) (i : ℕ) :
    matchedReplacementGaussianCellMass epsilon i =
      periodicExplicitGaussianCellMass epsilon i := by
  rw [periodicExplicitGaussianCellMass_eq_P1Cell]
  unfold matchedReplacementGaussianCellMass
  rw [matchedReplacementPairCell_integral_eq_explicit_cell]

/-- The COV-valid matched replacement cells inherit the actual explicit
allocation's first-order coefficient, index by index. -/
theorem matchedReplacementGaussianCell_firstOrder_tendsto (i : ℕ) :
    Tendsto (fun epsilon : ℝ =>
      epsilon⁻¹ * matchedReplacementGaussianCellMass epsilon i)
      (𝓝[>] (0 : ℝ)) (𝓝 (periodicExplicitFirstOrderCoefficient i)) := by
  simpa only [matchedReplacementGaussianCellMass_eq_explicit_cell] using
    periodicExplicitGaussianCell_firstOrder_tendsto i

theorem measurableSet_matchedReplacementCOVRegion :
    MeasurableSet matchedReplacementCOVRegion := by
  apply MeasurableSet.iUnion
  intro i
  apply (measurableSet_periodicExplicitPlaneCell 0 i).inter
  cases i with
  | zero =>
      exact nonlinearSheetSource_isOpen.measurableSet.preimage
        continuous_planeToPair.measurable
  | succ i =>
      exact isolatedCOVSource_isOpen.measurableSet.preimage
        continuous_planeToPair.measurable

/-- The complement of the matched replacement COV cells has an actual
uniform residual-energy gap, independently of canonical `hnonescape`. -/
theorem matchedReplacementCOVRegion_compl_energy_gap
    {x : Plane} (hx : x ∉ matchedReplacementCOVRegion) :
    (1 / 64 : ℝ) ≤ residualEnergy periodicNSRSSkeleton x := by
  have hnot : ¬ ‖periodicNSRSSkeleton.residual x‖ < 1 / 8 := by
    intro hsmall
    obtain ⟨i, hcell, hsource⟩ :=
      low_residual_has_matching_replacement_COV_owner x hsmall
    exact hx (Set.mem_iUnion.mpr ⟨i, ⟨hcell, hsource⟩⟩)
  have hnorm : (1 / 8 : ℝ) ≤ ‖periodicNSRSSkeleton.residual x‖ := le_of_not_gt hnot
  change (1 / 64 : ℝ) ≤ ‖periodicNSRSSkeleton.residual x‖ ^ 2
  nlinarith [norm_nonneg (periodicNSRSSkeleton.residual x)]

/-- The positive leading coefficient of the actual full Gaussian evidence
gives one eventual order-epsilon floor for the same replacement allocation. -/
theorem eventually_replacement_full_evidence_floor :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (explicitFirstOrderEvidenceCoefficient / 2) * epsilon ≤
        explicitFullGaussianEvidence epsilon := by
  have hpos : explicitFirstOrderEvidenceCoefficient / 2 <
      explicitFirstOrderEvidenceCoefficient := by
    linarith [explicitFirstOrderEvidenceCoefficient_pos]
  have hlim := explicitFullGaussianEvidence_firstOrder_tendsto
  have hfloor := hlim.eventually (Ioi_mem_nhds hpos)
  filter_upwards [self_mem_nhdsWithin, hfloor] with epsilon hepsilon hratio
  have hratio' : explicitFirstOrderEvidenceCoefficient / 2 ≤
      explicitFullGaussianEvidence epsilon / epsilon := by
    simpa only [inv_mul_eq_div] using hratio.le
  calc
    (explicitFirstOrderEvidenceCoefficient / 2) * epsilon ≤
        (explicitFullGaussianEvidence epsilon / epsilon) * epsilon :=
      mul_le_mul_of_nonneg_right hratio' hepsilon.le
    _ = explicitFullGaussianEvidence epsilon :=
      div_mul_cancel₀ _ (ne_of_gt hepsilon)

/-- The actual normalized posterior assigns vanishing probability to all
points lacking a matching deterministic replacement COV owner. This joins
the F-side source coverage, the explicit same-cell evidence asymptotic, and
the genuine posterior measure without using original canonical nonescape. -/
theorem explicitGaussianPosterior_unmatched_replacement_mass_tendsto_zero :
    Tendsto (fun epsilon : ℝ =>
      (explicitGaussianPosterior epsilon matchedReplacementCOVRegionᶜ).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let mu := gaussianDensityPrior periodicNSRSSkeleton
    (standardGaussianNormalizingConstant 2)
  letI : IsProbabilityMeasure mu :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  have henergy : Measurable (residualEnergy periodicNSRSSkeleton) :=
    measurable_residualEnergy periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
  have htail := energyGapPosteriorRegionWeight_tendsto_zero_of_eventual_evidence
    (evidenceFloor := explicitFirstOrderEvidenceCoefficient / 2)
    mu henergy (residualEnergy_nonneg periodicNSRSSkeleton)
    (by norm_num : (0 : ℝ) < 1 / 64)
    (by have := explicitFirstOrderEvidenceCoefficient_pos; positivity)
    1 matchedReplacementCOVRegionᶜ
    measurableSet_matchedReplacementCOVRegion.compl
    (fun x hx => matchedReplacementCOVRegion_compl_energy_gap hx) ?_
  · apply htail.congr'
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    rw [explicitGaussianPosterior_eventMass_eq_ratio hepsilon _
      measurableSet_matchedReplacementCOVRegion.compl]
    rfl
  · filter_upwards [eventually_replacement_full_evidence_floor] with epsilon hfloor
    simpa [energyGapEvidence, explicitFullGaussianEvidence, mu,
      residualGaussianLikelihood_eq_energyGapLikelihood] using hfloor

end
end VPSP.N2PeriodicReplacementMatchedPosteriorCoverage20260927

#print axioms VPSP.N2PeriodicReplacementMatchedPosteriorCoverage20260927.matchedReplacementCOVRegion_compl_energy_gap
#print axioms VPSP.N2PeriodicReplacementMatchedPosteriorCoverage20260927.matchedReplacementPairCell_COV
#print axioms VPSP.N2PeriodicReplacementMatchedPosteriorCoverage20260927.matchedReplacementGaussianCellMass_eq_explicit_cell
#print axioms VPSP.N2PeriodicReplacementMatchedPosteriorCoverage20260927.matchedReplacementGaussianCell_firstOrder_tendsto
#print axioms VPSP.N2PeriodicReplacementMatchedPosteriorCoverage20260927.explicitGaussianPosterior_unmatched_replacement_mass_tendsto_zero
