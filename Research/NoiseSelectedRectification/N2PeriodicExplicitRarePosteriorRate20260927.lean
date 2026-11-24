import Research.NoiseSelectedRectification.N2PeriodicExplicitFullEvidenceSecondOrderPositivity20260927

/-! First rare-component posterior rates for the separate explicit periodic
Plane atlas under the actual full-evidence Gaussian posterior. -/

namespace VPSP.N2PeriodicExplicitRarePosteriorRate20260927

open Filter MeasureTheory Set Topology
open VPSP.N2PeriodicExplicitPlaneAtlasBridge20260927
open VPSP.N2PeriodicExplicitCellwiseGaussianCoefficient20260927
open VPSP.N2PeriodicExplicitIsolatedSecondOrderAtoms20260927
open VPSP.N2PeriodicExplicitIsolatedAggregateSecondOrder20260927
open VPSP.N2PeriodicExplicitFullEvidenceSecondOrder20260927
open VPSP.N2PeriodicExplicitFullEvidenceSecondOrderPositivity20260927
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P1PeriodicMixedCodimensionGaussianTail

noncomputable section

def explicitGaussianPosterior (epsilon : ℝ) : Measure Plane :=
  residualPosteriorMeasure periodicNSRSSkeleton
    (gaussianDensityPrior periodicNSRSSkeleton (standardGaussianNormalizingConstant 2))
    epsilon

def explicitIsolatedPosteriorMass (epsilon : ℝ) : ℝ :=
  (explicitGaussianPosterior epsilon explicitIsolatedPlaneUnion).toReal

def explicitIsolatedCellPosteriorMass (epsilon : ℝ) (i : ℕ) : ℝ :=
  (explicitGaussianPosterior epsilon (periodicExplicitPlaneCell 0 (i + 1))).toReal

theorem explicitGaussianPosterior_eventMass_eq_ratio
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (S : Set Plane) (hS : MeasurableSet S) :
    (explicitGaussianPosterior epsilon S).toReal =
      (∫ x in S, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
        gaussianDensityPrior periodicNSRSSkeleton (standardGaussianNormalizingConstant 2)) /
          explicitFullGaussianEvidence epsilon := by
  let mu := gaussianDensityPrior periodicNSRSSkeleton (standardGaussianNormalizingConstant 2)
  letI : IsProbabilityMeasure mu :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  have htest := integral_test_residualPosteriorMeasure_eq_normalized_numerator
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    mu hepsilon (S.indicator (fun _ : Plane => (1 : ℝ)))
  have hleft : (∫ z : Plane, S.indicator (fun _ : Plane => (1 : ℝ)) z ∂
      explicitGaussianPosterior epsilon) = (explicitGaussianPosterior epsilon S).toReal := by
    rw [integral_indicator hS]
    rw [setIntegral_const]
    simp only [smul_eq_mul, mul_one]
    rfl
  have hright : (∫ x : Plane,
      S.indicator (fun _ : Plane => (1 : ℝ)) x *
        residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂mu) =
      ∫ x in S, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂mu := by
    rw [← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ S <;> simp [Set.indicator, hx]
  rw [← hleft, ← hright]
  convert htest using 1
  · rfl
  · unfold explicitFullGaussianEvidence
    rw [VPSP.P2NSRSPromotedComplementTail.residualGaussianLikelihood_eq_energyGapLikelihood]
    rfl

theorem explicitIsolatedPosteriorMass_eq_ratio {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    explicitIsolatedPosteriorMass epsilon =
      explicitIsolatedUnionLikelihood epsilon / explicitFullGaussianEvidence epsilon := by
  unfold explicitIsolatedPosteriorMass explicitIsolatedUnionLikelihood
  exact explicitGaussianPosterior_eventMass_eq_ratio hepsilon
    explicitIsolatedPlaneUnion measurableSet_explicitIsolatedPlaneUnion

theorem explicitIsolatedCellPosteriorMass_eq_ratio {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (i : ℕ) :
    explicitIsolatedCellPosteriorMass epsilon i =
      periodicExplicitGaussianCellMass epsilon (i + 1) /
        explicitFullGaussianEvidence epsilon := by
  unfold explicitIsolatedCellPosteriorMass periodicExplicitGaussianCellMass
  exact explicitGaussianPosterior_eventMass_eq_ratio hepsilon
    (periodicExplicitPlaneCell 0 (i + 1))
    (measurableSet_periodicExplicitPlaneCell 0 (i + 1))

theorem explicitFullGaussianEvidence_pos (epsilon : ℝ) :
    0 < explicitFullGaussianEvidence epsilon := by
  unfold explicitFullGaussianEvidence
  rw [periodicNSRS_standardGaussianEvidence_eq_normalizingConstant_mul_periodicEvidence]
  exact mul_pos (standardGaussianNormalizingConstant_pos 2) (periodicEvidence_pos epsilon)

theorem explicitFullGaussianEvidence_firstOrder_tendsto :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ * explicitFullGaussianEvidence epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 explicitFirstOrderEvidenceCoefficient) := by
  simpa [explicitFullGaussianEvidence, explicitFirstOrderEvidenceCoefficient] using
    periodicExplicitGaussianEvidence_firstOrder_tendsto_coefficientSum

/-- The actual posterior mass of the isolated union is a rare component
with a strictly positive first-order coefficient `A/L`. -/
theorem explicitIsolatedPosteriorMass_div_epsilon_tendsto :
    Tendsto (fun epsilon : ℝ => explicitIsolatedPosteriorMass epsilon / epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (isolatedSecondOrderTotalCoefficient /
        explicitFirstOrderEvidenceCoefficient)) := by
  have hratio := explicitIsolatedUnionLikelihood_secondOrder_tendsto.div
    explicitFullGaussianEvidence_firstOrder_tendsto
    (ne_of_gt explicitFirstOrderEvidenceCoefficient_pos)
  have hidentity : (fun epsilon : ℝ => explicitIsolatedPosteriorMass epsilon / epsilon)
      =ᶠ[𝓝[>] (0 : ℝ)]
      (fun epsilon => ((epsilon ^ 2)⁻¹ * explicitIsolatedUnionLikelihood epsilon) /
        (epsilon⁻¹ * explicitFullGaussianEvidence epsilon)) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hpos : 0 < epsilon := hepsilon
    rw [explicitIsolatedPosteriorMass_eq_ratio hpos]
    field_simp [ne_of_gt hpos, ne_of_gt (explicitFullGaussianEvidence_pos epsilon)]
  exact hratio.congr' hidentity.symm

theorem explicitIsolatedPosteriorRate_pos :
    0 < isolatedSecondOrderTotalCoefficient /
      explicitFirstOrderEvidenceCoefficient :=
  div_pos isolatedSecondOrderTotalCoefficient_pos
    explicitFirstOrderEvidenceCoefficient_pos

theorem explicitIsolatedPosteriorMass_tendsto_zero :
    Tendsto explicitIsolatedPosteriorMass (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := (tendsto_id.mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)).mul
      explicitIsolatedPosteriorMass_div_epsilon_tendsto
  have hidentity : (fun epsilon : ℝ => epsilon *
      (explicitIsolatedPosteriorMass epsilon / epsilon)) =ᶠ[𝓝[>] (0 : ℝ)]
      explicitIsolatedPosteriorMass := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact mul_div_cancel₀ _ (ne_of_gt hepsilon)
  simpa using h.congr' hidentity

/-- Each fixed isolated Plane cell has its own positive rare-event rate. -/
theorem explicitIsolatedCellPosteriorMass_div_epsilon_tendsto (i : ℕ) :
    Tendsto (fun epsilon : ℝ => explicitIsolatedCellPosteriorMass epsilon i / epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (isolatedSecondOrderCoefficient i /
        explicitFirstOrderEvidenceCoefficient)) := by
  have hcell : Tendsto (fun epsilon : ℝ => (epsilon ^ 2)⁻¹ *
      periodicExplicitGaussianCellMass epsilon (i + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (isolatedSecondOrderCoefficient i)) := by
    exact periodicExplicitGaussianIsolatedCell_secondOrder_tendsto_normalized i
  have hratio := hcell.div explicitFullGaussianEvidence_firstOrder_tendsto
    (ne_of_gt explicitFirstOrderEvidenceCoefficient_pos)
  have hidentity : (fun epsilon : ℝ => explicitIsolatedCellPosteriorMass epsilon i / epsilon)
      =ᶠ[𝓝[>] (0 : ℝ)]
      (fun epsilon => ((epsilon ^ 2)⁻¹ *
        periodicExplicitGaussianCellMass epsilon (i + 1)) /
          (epsilon⁻¹ * explicitFullGaussianEvidence epsilon)) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hpos : 0 < epsilon := hepsilon
    rw [explicitIsolatedCellPosteriorMass_eq_ratio hpos]
    field_simp [ne_of_gt hpos, ne_of_gt (explicitFullGaussianEvidence_pos epsilon)]
  exact hratio.congr' hidentity.symm

theorem explicitIsolatedCellPosteriorRate_pos (i : ℕ) :
    0 < isolatedSecondOrderCoefficient i /
      explicitFirstOrderEvidenceCoefficient :=
  div_pos (isolatedSecondOrderCoefficient_pos i)
    explicitFirstOrderEvidenceCoefficient_pos

#print axioms VPSP.N2PeriodicExplicitRarePosteriorRate20260927.explicitIsolatedPosteriorMass_div_epsilon_tendsto
#print axioms VPSP.N2PeriodicExplicitRarePosteriorRate20260927.explicitIsolatedCellPosteriorMass_div_epsilon_tendsto

end
end VPSP.N2PeriodicExplicitRarePosteriorRate20260927
