import Research.NoiseSelectedRectification.N2PeriodicPerturbedSheetSecondOrder20260927
import Research.NoiseSelectedRectification.N2PeriodicExplicitFullEvidenceSecondOrderPositivity20260927

/-! Full two-term evidence for a genuinely non-sine periodic residual. -/

namespace VPSP.N2PeriodicPerturbedFullEvidenceSecondOrder20260927

open Filter MeasureTheory Set Topology
open VPSP.N2PeriodicPerturbedPhysicalEvidence20260927
open VPSP.N2PeriodicPerturbedSheetSecondOrder20260927
open VPSP.N2PeriodicExplicitIsolatedAggregateSecondOrder20260927
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.P2NSRSGaussianDensityPrior

noncomputable section

def perturbedFullGaussianEvidence (epsilon : ℝ) : ℝ :=
  standardGaussianNormalizingConstant 2 * perturbedEvidence epsilon

theorem measurableSet_perturbedPhysicalIsolatedUnion :
    MeasurableSet perturbedPhysicalIsolatedUnion := by
  unfold perturbedPhysicalIsolatedUnion
  exact MeasurableSet.iUnion fun i => measurableSet_periodicIsolatedTube _

theorem disjoint_perturbedPhysicalSheet_isolated :
    Disjoint periodicSheetTube perturbedPhysicalIsolatedUnion := by
  apply Set.disjoint_left.mpr
  intro z hzsheet hzisolate
  obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp hzisolate
  exact Set.disjoint_left.mp (periodicSheetTube_disjoint_isolatedTube _) hzsheet hzi

theorem perturbedFullGaussianEvidence_eq_threePieces (epsilon : ℝ) :
    perturbedFullGaussianEvidence epsilon =
      perturbedPhysicalSheetMass epsilon +
        perturbedPhysicalIsolatedMass epsilon +
          perturbedPhysicalCemeteryMass epsilon := by
  let region : Set (ℝ × ℝ) := periodicSheetTube ∪ perturbedPhysicalIsolatedUnion
  have hregion : MeasurableSet region :=
    measurableSet_periodicSheetTube.union measurableSet_perturbedPhysicalIsolatedUnion
  have hsplit := (integral_add_compl hregion
    (integrable_perturbedPosteriorDensity epsilon)).symm
  have hcemetery : regionᶜ = periodicTubeCemetery 0 := by
    unfold region periodicTubeCemetery
    congr 1
    ext z
    constructor
    · intro hz
      rcases hz with hz | hz
      · exact Set.mem_iUnion.mpr ⟨0, hz⟩
      · obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp hz
        exact Set.mem_iUnion.mpr ⟨i + 1, hzi⟩
    · intro hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      cases i with
      | zero => exact Or.inl hi
      | succ i => exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩)
  rw [hcemetery] at hsplit
  have hunion := setIntegral_union disjoint_perturbedPhysicalSheet_isolated
    measurableSet_perturbedPhysicalIsolatedUnion
    (integrable_perturbedPosteriorDensity epsilon).integrableOn
    (integrable_perturbedPosteriorDensity epsilon).integrableOn
  unfold perturbedFullGaussianEvidence perturbedEvidence
    perturbedPhysicalSheetMass perturbedPhysicalIsolatedMass
    perturbedPhysicalCemeteryMass
  rw [hsplit, hunion]
  ring

theorem perturbedFullGaussianEvidence_secondOrder_tendsto :
    Tendsto (fun epsilon : ℝ =>
      (perturbedFullGaussianEvidence epsilon -
        perturbedSheetFirstOrderCoefficient * epsilon) / epsilon ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 isolatedSecondOrderTotalCoefficient) := by
  have hsheet := perturbedPhysicalSheetMass_secondOrder_remainder_tendsto_zero
  have hisolated := perturbedPhysicalIsolatedMass_secondOrder_tendsto
  have hcemetery := perturbedPhysicalCemeteryMass_secondOrder_tendsto_zero
  have hsum := (hsheet.add hisolated).add hcemetery
  have hidentity : (fun epsilon : ℝ =>
      (perturbedFullGaussianEvidence epsilon -
        perturbedSheetFirstOrderCoefficient * epsilon) / epsilon ^ 2) =
      (fun epsilon =>
        (perturbedPhysicalSheetMass epsilon -
          epsilon * perturbedSheetFirstOrderCoefficient) / epsilon ^ 2 +
        (epsilon ^ 2)⁻¹ * perturbedPhysicalIsolatedMass epsilon +
        (epsilon ^ 2)⁻¹ * perturbedPhysicalCemeteryMass epsilon) := by
    funext epsilon
    rw [perturbedFullGaussianEvidence_eq_threePieces]
    ring
  have hevent : (fun epsilon : ℝ =>
      (perturbedFullGaussianEvidence epsilon -
        perturbedSheetFirstOrderCoefficient * epsilon) / epsilon ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun epsilon =>
        (perturbedPhysicalSheetMass epsilon -
          epsilon * perturbedSheetFirstOrderCoefficient) / epsilon ^ 2 +
        (epsilon ^ 2)⁻¹ * perturbedPhysicalIsolatedMass epsilon +
        (epsilon ^ 2)⁻¹ * perturbedPhysicalCemeteryMass epsilon) :=
    Filter.Eventually.of_forall fun epsilon => congrFun hidentity epsilon
  simpa only [zero_add, add_zero] using hsum.congr' hevent.symm

theorem perturbedFullGaussianEvidence_secondOrder_remainder_tendsto_zero :
    Tendsto (fun epsilon : ℝ =>
      (perturbedFullGaussianEvidence epsilon -
        perturbedSheetFirstOrderCoefficient * epsilon -
          isolatedSecondOrderTotalCoefficient * epsilon ^ 2) / epsilon ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := (perturbedFullGaussianEvidence_secondOrder_tendsto.sub_const
    isolatedSecondOrderTotalCoefficient)
  have hidentity : (fun epsilon : ℝ =>
      (perturbedFullGaussianEvidence epsilon -
        perturbedSheetFirstOrderCoefficient * epsilon -
          isolatedSecondOrderTotalCoefficient * epsilon ^ 2) / epsilon ^ 2)
      =ᶠ[𝓝[>] (0 : ℝ)]
      (fun epsilon =>
        (perturbedFullGaussianEvidence epsilon -
          perturbedSheetFirstOrderCoefficient * epsilon) / epsilon ^ 2 -
            isolatedSecondOrderTotalCoefficient) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    change 0 < epsilon at hepsilon
    field_simp [ne_of_gt (sq_pos_of_pos hepsilon)]
  simpa using h.congr' hidentity.symm

theorem perturbedSheetFirstOrderCoefficient_pos :
    0 < perturbedSheetFirstOrderCoefficient := by
  unfold perturbedSheetFirstOrderCoefficient
  apply mul_pos (standardGaussianNormalizingConstant_pos 2)
  have hcont : Continuous perturbedSheetLimitDensity := by
    unfold perturbedSheetLimitDensity perturbedSheetRatio
      periodicSheetRescaledLimitDensity
      VPSP.N2PeriodicPerturbedProfileIsolatedAtoms20260927.perturbedPeriodicProfile
    fun_prop
  apply integral_pos_of_integrable_nonneg_nonzero hcont
    integrable_perturbedSheetLimitDensity (x := ((0 : ℝ), (0 : ℝ)))
  · intro p
    unfold perturbedSheetLimitDensity periodicSheetRescaledLimitDensity
    exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _)
      (Real.exp_nonneg _))
  · unfold perturbedSheetLimitDensity perturbedSheetRatio
      periodicSheetRescaledLimitDensity
    positivity

theorem perturbedFullGaussianEvidence_two_positive_coefficients :
    0 < perturbedSheetFirstOrderCoefficient ∧
      0 < isolatedSecondOrderTotalCoefficient := by
  exact ⟨perturbedSheetFirstOrderCoefficient_pos,
    VPSP.N2PeriodicExplicitFullEvidenceSecondOrderPositivity20260927.isolatedSecondOrderTotalCoefficient_pos⟩

#print axioms perturbedFullGaussianEvidence_secondOrder_remainder_tendsto_zero

end
end VPSP.N2PeriodicPerturbedFullEvidenceSecondOrder20260927
