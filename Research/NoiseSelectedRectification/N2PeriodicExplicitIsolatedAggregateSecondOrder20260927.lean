import Research.NoiseSelectedRectification.N2PeriodicExplicitIsolatedSecondOrderAtoms20260927

/-! Countable second-order conservation for the isolated boxes of the
separate explicit periodic Plane atlas. -/

namespace VPSP.N2PeriodicExplicitIsolatedAggregateSecondOrder20260927

open Filter MeasureTheory Set Topology
open VPSP.N2PeriodicExplicitCellwiseGaussianCoefficient20260927
open VPSP.N2PeriodicExplicitIsolatedSecondOrderAtoms20260927
open VPSP.N2PeriodicExplicitPlaneAtlasBridge20260927
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSPeriodicCleanCompatibility

noncomputable section

def isolatedSecondOrderCoefficient (i : ℕ) : ℝ :=
  Real.exp (-((periodicIsolatedIndex i : ℝ) ^ 2 + 1) / 2) / Real.pi

def isolatedScaledCellMass (epsilon : ℝ) (i : ℕ) : ℝ :=
  (epsilon ^ 2)⁻¹ * periodicExplicitGaussianCellMass epsilon (i + 1)

def isolatedAggregateMajorant (i : ℕ) : ℝ :=
  (standardGaussianNormalizingConstant 2 * (4 * Real.pi) * Real.exp (1 / 32 : ℝ)) *
    periodicIsolatedGaussianBudget i

def isolatedSecondOrderTotalCoefficient : ℝ :=
  ∑' i : ℕ, isolatedSecondOrderCoefficient i

theorem isolatedSecondOrderCoefficient_nonneg (i : ℕ) :
    0 ≤ isolatedSecondOrderCoefficient i := by
  unfold isolatedSecondOrderCoefficient
  positivity

theorem isolatedSecondOrderCoefficient_le_budget (i : ℕ) :
    isolatedSecondOrderCoefficient i ≤
      Real.pi⁻¹ * periodicIsolatedGaussianBudget i := by
  unfold isolatedSecondOrderCoefficient periodicIsolatedGaussianBudget
  rw [div_eq_mul_inv, mul_comm]
  apply mul_le_mul_of_nonneg_left
  · apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (periodicIsolatedIndex i : ℝ)]
  · positivity

theorem summable_isolatedSecondOrderCoefficient :
    Summable isolatedSecondOrderCoefficient := by
  apply (summable_periodicIsolatedGaussianBudget.mul_left Real.pi⁻¹).of_nonneg_of_le
  · exact isolatedSecondOrderCoefficient_nonneg
  · exact isolatedSecondOrderCoefficient_le_budget

theorem summable_isolatedAggregateMajorant :
    Summable isolatedAggregateMajorant := by
  unfold isolatedAggregateMajorant
  exact summable_periodicIsolatedGaussianBudget.mul_left _

theorem isolatedScaledCellMass_nonneg {epsilon : ℝ} (hepsilon : 0 < epsilon) (i : ℕ) :
    0 ≤ isolatedScaledCellMass epsilon i := by
  unfold isolatedScaledCellMass
  rw [periodicExplicitGaussianCellMass_eq_P1Cell]
  apply mul_nonneg (by positivity)
  apply mul_nonneg (standardGaussianNormalizingConstant_pos 2).le
  exact integral_nonneg fun x => periodicPosteriorDensity_nonneg epsilon x

theorem isolatedScaledCellMass_le_majorant {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (i : ℕ) :
    isolatedScaledCellMass epsilon i ≤ isolatedAggregateMajorant i := by
  have hlocal := periodicPosteriorDensity_isolatedTube_mass_le hepsilon i
  have hsq : 0 < epsilon ^ 2 := sq_pos_of_pos hepsilon
  have hscaled := mul_le_mul_of_nonneg_left hlocal (inv_nonneg.mpr hsq.le)
  unfold isolatedScaledCellMass isolatedAggregateMajorant
  rw [periodicExplicitGaussianCellMass_eq_P1Cell]
  have hC : 0 ≤ standardGaussianNormalizingConstant 2 :=
    (standardGaussianNormalizingConstant_pos 2).le
  have hbound := mul_le_mul_of_nonneg_left hscaled hC
  calc
    (epsilon ^ 2)⁻¹ * (standardGaussianNormalizingConstant 2 *
        ∫ x in periodicIsolatedTube (periodicIsolatedIndex i),
          periodicPosteriorDensity epsilon x ∂volume) =
      standardGaussianNormalizingConstant 2 * ((epsilon ^ 2)⁻¹ *
        ∫ x in periodicIsolatedTube (periodicIsolatedIndex i),
          periodicPosteriorDensity epsilon x ∂volume) := by ring
    _ ≤ standardGaussianNormalizingConstant 2 * ((epsilon ^ 2)⁻¹ *
        ((Real.exp (1 / 32 : ℝ) * periodicIsolatedGaussianBudget i) *
          (4 * Real.pi * epsilon ^ 2))) := hbound
    _ = (standardGaussianNormalizingConstant 2 * (4 * Real.pi) *
        Real.exp (1 / 32 : ℝ)) * periodicIsolatedGaussianBudget i := by
      field_simp [ne_of_gt hsq]

theorem isolatedScaledCellMass_tendsto (i : ℕ) :
    Tendsto (fun epsilon : ℝ => isolatedScaledCellMass epsilon i)
      (𝓝[>] (0 : ℝ)) (𝓝 (isolatedSecondOrderCoefficient i)) := by
  exact periodicExplicitGaussianIsolatedCell_secondOrder_tendsto_normalized i

theorem isolatedScaledCellMass_tsum_tendsto :
    Tendsto (fun epsilon : ℝ => ∑' i : ℕ, isolatedScaledCellMass epsilon i)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑' i : ℕ, isolatedSecondOrderCoefficient i)) := by
  apply tendsto_tsum_of_dominated_convergence summable_isolatedAggregateMajorant
    isolatedScaledCellMass_tendsto
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  intro i
  have hpos : 0 < epsilon := hepsilon
  rw [Real.norm_eq_abs, abs_of_nonneg (isolatedScaledCellMass_nonneg hpos i)]
  exact isolatedScaledCellMass_le_majorant hpos i

def explicitIsolatedPlaneUnion : Set Plane :=
  ⋃ i : ℕ, periodicExplicitPlaneCell 0 (i + 1)

def explicitIsolatedUnionLikelihood (epsilon : ℝ) : ℝ :=
  ∫ x in explicitIsolatedPlaneUnion,
    residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
      gaussianDensityPrior periodicNSRSSkeleton (standardGaussianNormalizingConstant 2)

theorem integrable_explicitGaussianLikelihood {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Integrable (residualGaussianLikelihood periodicNSRSSkeleton epsilon)
      (gaussianDensityPrior periodicNSRSSkeleton (standardGaussianNormalizingConstant 2)) := by
  let mu := gaussianDensityPrior periodicNSRSSkeleton (standardGaussianNormalizingConstant 2)
  letI : IsProbabilityMeasure mu :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  have hlike : AEStronglyMeasurable
      (residualGaussianLikelihood periodicNSRSSkeleton epsilon) mu :=
    (continuous_residualGaussianLikelihood periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility epsilon).aestronglyMeasurable
  refine (integrable_const (1 : ℝ)).mono' hlike ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg
      (residualGaussianLikelihood_nonneg_le_one periodicNSRSSkeleton hepsilon x).1]
    exact (residualGaussianLikelihood_nonneg_le_one periodicNSRSSkeleton hepsilon x).2

theorem explicitIsolatedUnionLikelihood_eq_tsum {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    explicitIsolatedUnionLikelihood epsilon =
      ∑' i : ℕ, periodicExplicitGaussianCellMass epsilon (i + 1) := by
  unfold explicitIsolatedUnionLikelihood explicitIsolatedPlaneUnion
  exact integral_iUnion
    (fun i => measurableSet_periodicExplicitPlaneCell 0 (i + 1))
    (by
      intro i j hij
      exact periodicExplicitPlaneCell_pairwise_disjoint 0 (Nat.succ_injective.ne hij))
    (integrable_explicitGaussianLikelihood hepsilon).integrableOn

theorem explicitIsolatedUnionLikelihood_secondOrder_tendsto :
    Tendsto (fun epsilon : ℝ => (epsilon ^ 2)⁻¹ *
      explicitIsolatedUnionLikelihood epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 isolatedSecondOrderTotalCoefficient) := by
  have hidentity : (fun epsilon : ℝ => (epsilon ^ 2)⁻¹ *
      explicitIsolatedUnionLikelihood epsilon) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun epsilon => ∑' i : ℕ, isolatedScaledCellMass epsilon i) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hpos : 0 < epsilon := hepsilon
    rw [explicitIsolatedUnionLikelihood_eq_tsum hpos]
    have hscaled : Summable (fun i : ℕ => isolatedScaledCellMass epsilon i) :=
      summable_isolatedAggregateMajorant.of_nonneg_of_le
      (fun i => isolatedScaledCellMass_nonneg hpos i)
      (fun i => isolatedScaledCellMass_le_majorant hpos i)
    have hmass : Summable (fun i : ℕ => periodicExplicitGaussianCellMass epsilon (i + 1)) := by
      have hEq : (fun i : ℕ => periodicExplicitGaussianCellMass epsilon (i + 1)) =
          (fun i => epsilon ^ 2 * isolatedScaledCellMass epsilon i) := by
        funext i
        unfold isolatedScaledCellMass
        field_simp [ne_of_gt (sq_pos_of_pos hpos)]
      rw [hEq]
      exact hscaled.mul_left _
    rw [← hmass.tsum_mul_left ((epsilon ^ 2)⁻¹)]
    congr 1
  exact isolatedScaledCellMass_tsum_tendsto.congr' hidentity.symm

#print axioms VPSP.N2PeriodicExplicitIsolatedAggregateSecondOrder20260927.explicitIsolatedUnionLikelihood_secondOrder_tendsto

#print axioms VPSP.N2PeriodicExplicitIsolatedAggregateSecondOrder20260927.isolatedScaledCellMass_tsum_tendsto

end
end VPSP.N2PeriodicExplicitIsolatedAggregateSecondOrder20260927
