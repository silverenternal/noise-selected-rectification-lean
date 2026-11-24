import Research.NoiseSelectedRectification.N2PeriodicExplicitSheetSecondOrderAtoms20260927

/-! Full actual periodic Gaussian-prior evidence through order epsilon²,
assembled with the separate explicit Plane atlas. -/

namespace VPSP.N2PeriodicExplicitFullEvidenceSecondOrder20260927

open Filter MeasureTheory Set Topology
open VPSP.N2PeriodicExplicitPlaneAtlasBridge20260927
open VPSP.N2PeriodicExplicitCellwiseGaussianCoefficient20260927
open VPSP.N2PeriodicExplicitIsolatedAggregateSecondOrder20260927
open VPSP.N2PeriodicExplicitSheetSecondOrderAtoms20260927
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSFibreSkeleton
open VPSP.P1PeriodicMixedCodimensionRescaledSheet

noncomputable section

def explicitFullGaussianEvidence (epsilon : ℝ) : ℝ :=
  ∫ x : Plane, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
    gaussianDensityPrior periodicNSRSSkeleton (standardGaussianNormalizingConstant 2)

def explicitFirstOrderEvidenceCoefficient : ℝ :=
  standardGaussianNormalizingConstant 2 *
    ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume

def explicitCemeteryGaussianLikelihood (epsilon : ℝ) : ℝ :=
  ∫ x in periodicExplicitPlaneCemetery 0,
    residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
      gaussianDensityPrior periodicNSRSSkeleton (standardGaussianNormalizingConstant 2)

theorem explicitPlaneCellUnion_eq_sheet_union_isolated :
    (⋃ i : ℕ, periodicExplicitPlaneCell 0 i) =
      periodicExplicitPlaneCell 0 0 ∪ explicitIsolatedPlaneUnion := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    cases i with
    | zero => exact Or.inl hi
    | succ i => exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩)
  · intro hx
    rcases hx with hx | hx
    · exact Set.mem_iUnion.mpr ⟨0, hx⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨i + 1, hi⟩

theorem measurableSet_explicitIsolatedPlaneUnion :
    MeasurableSet explicitIsolatedPlaneUnion :=
  MeasurableSet.iUnion fun i => measurableSet_periodicExplicitPlaneCell 0 (i + 1)

theorem disjoint_explicitSheet_isolatedUnion :
    Disjoint (periodicExplicitPlaneCell 0 0) explicitIsolatedPlaneUnion := by
  apply Set.disjoint_left.mpr
  intro x hxsheet hxisol
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxisol
  exact Set.disjoint_left.mp
    (periodicExplicitPlaneCell_pairwise_disjoint 0 (by omega : 0 ≠ i + 1))
    hxsheet hxi

theorem explicitFullGaussianEvidence_eq_threePieces {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    explicitFullGaussianEvidence epsilon =
      periodicExplicitGaussianCellMass epsilon 0 +
        explicitIsolatedUnionLikelihood epsilon +
          explicitCemeteryGaussianLikelihood epsilon := by
  let mu := gaussianDensityPrior periodicNSRSSkeleton (standardGaussianNormalizingConstant 2)
  let f := residualGaussianLikelihood periodicNSRSSkeleton epsilon
  have hf : Integrable f mu := integrable_explicitGaussianLikelihood hepsilon
  have hregion : MeasurableSet
      (periodicExplicitPlaneCell 0 0 ∪ explicitIsolatedPlaneUnion) :=
    (measurableSet_periodicExplicitPlaneCell 0 0).union
      measurableSet_explicitIsolatedPlaneUnion
  have hsplit := (integral_add_compl hregion hf).symm
  rw [← explicitPlaneCellUnion_eq_sheet_union_isolated] at hsplit
  have hphysical : (⋃ i : ℕ, periodicExplicitPlaneCell 0 i)ᶜ =
      periodicExplicitPlaneCemetery 0 := rfl
  rw [hphysical] at hsplit
  have hunion := setIntegral_union disjoint_explicitSheet_isolatedUnion
    measurableSet_explicitIsolatedPlaneUnion hf.integrableOn hf.integrableOn
  change (∫ x : Plane, f x ∂mu) = _
  rw [hsplit, explicitPlaneCellUnion_eq_sheet_union_isolated, hunion]
  rfl

theorem explicitCemeteryGaussianLikelihood_secondOrder_tendsto_zero :
    Tendsto (fun epsilon : ℝ =>
      explicitCemeteryGaussianLikelihood epsilon / epsilon ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  unfold explicitCemeteryGaussianLikelihood
  letI : IsProbabilityMeasure
      (gaussianDensityPrior periodicNSRSSkeleton (standardGaussianNormalizingConstant 2)) :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  exact periodicExplicitPlaneCemetery_rescaled_likelihood_tendsto_zero
    (gaussianDensityPrior periodicNSRSSkeleton (standardGaussianNormalizingConstant 2)) 2

theorem explicitFullGaussianEvidence_secondOrder_tendsto :
    Tendsto (fun epsilon : ℝ =>
      (explicitFullGaussianEvidence epsilon -
        explicitFirstOrderEvidenceCoefficient * epsilon) / epsilon ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 isolatedSecondOrderTotalCoefficient) := by
  have hsheet := periodicExplicitGaussianSheetCell_secondOrder_remainder_tendsto_zero
  have hisolated := explicitIsolatedUnionLikelihood_secondOrder_tendsto
  have hcemetery := explicitCemeteryGaussianLikelihood_secondOrder_tendsto_zero
  have hsum := (hsheet.add hisolated).add hcemetery
  have hidentity : (fun epsilon : ℝ =>
      (explicitFullGaussianEvidence epsilon -
        explicitFirstOrderEvidenceCoefficient * epsilon) / epsilon ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun epsilon =>
        (periodicExplicitGaussianCellMass epsilon 0 -
          epsilon * explicitFirstOrderEvidenceCoefficient) / epsilon ^ 2 +
        (epsilon ^ 2)⁻¹ * explicitIsolatedUnionLikelihood epsilon +
        explicitCemeteryGaussianLikelihood epsilon / epsilon ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hpos : 0 < epsilon := hepsilon
    rw [explicitFullGaussianEvidence_eq_threePieces hpos]
    unfold explicitFirstOrderEvidenceCoefficient
    ring
  simpa [explicitFirstOrderEvidenceCoefficient] using hsum.congr' hidentity.symm

/-- The actual evidence expansion `E(ε) = L ε + A ε² + o(ε²)` for the
periodic Gaussian-prior model, proved via the separate explicit atlas. -/
theorem explicitFullGaussianEvidence_secondOrder_remainder_tendsto_zero :
    Tendsto (fun epsilon : ℝ =>
      (explicitFullGaussianEvidence epsilon -
        explicitFirstOrderEvidenceCoefficient * epsilon -
          isolatedSecondOrderTotalCoefficient * epsilon ^ 2) / epsilon ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := (explicitFullGaussianEvidence_secondOrder_tendsto.sub_const
    isolatedSecondOrderTotalCoefficient)
  have hidentity : (fun epsilon : ℝ =>
      (explicitFullGaussianEvidence epsilon -
        explicitFirstOrderEvidenceCoefficient * epsilon -
          isolatedSecondOrderTotalCoefficient * epsilon ^ 2) / epsilon ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun epsilon =>
        (explicitFullGaussianEvidence epsilon -
          explicitFirstOrderEvidenceCoefficient * epsilon) / epsilon ^ 2 -
            isolatedSecondOrderTotalCoefficient) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hpos : 0 < epsilon := hepsilon
    field_simp [ne_of_gt (sq_pos_of_pos hpos)]
  simpa using h.congr' hidentity.symm

#print axioms VPSP.N2PeriodicExplicitFullEvidenceSecondOrder20260927.explicitFullGaussianEvidence_secondOrder_tendsto
#print axioms VPSP.N2PeriodicExplicitFullEvidenceSecondOrder20260927.explicitFullGaussianEvidence_secondOrder_remainder_tendsto_zero

end
end VPSP.N2PeriodicExplicitFullEvidenceSecondOrder20260927
