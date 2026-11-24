import Research.NoiseSelectedRectification.N2GenericTwoTermPhysicalAllocation20260927
import Research.NoiseSelectedRectification.N2PeriodicExplicitFullEvidenceSecondOrder20260927

/-! The explicit periodic Plane atlas satisfies every analytic hypothesis of the
generic mixed-codimension two-term physical-allocation criterion. This does
not identify these explicit cells with canonical selected cells. -/

namespace VPSP.N2PeriodicExplicitStrongChartCriterionInstance20260927

open Filter MeasureTheory Topology
open VPSP.N2GenericTwoTermPhysicalAllocation20260927
open VPSP.N2PeriodicExplicitFullEvidenceSecondOrder20260927
open VPSP.N2PeriodicExplicitSheetSecondOrderAtoms20260927
open VPSP.N2PeriodicExplicitIsolatedAggregateSecondOrder20260927
open VPSP.N2PeriodicExplicitCellwiseGaussianCoefficient20260927
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P2NSRSGaussianDensityPrior

noncomputable section

private def C : ℝ := standardGaussianNormalizingConstant 2

private theorem C_pos : 0 < C := standardGaussianNormalizingConstant_pos 2

private def sheetScaledQuotient (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  C * sheetDifferenceQuotient epsilon p

private def sheetScaledVariation (p : ℝ × ℝ) : ℝ :=
  C * sheetFirstVariation p

private def sheetScaledMajorant (p : ℝ × ℝ) : ℝ :=
  C * sheetQuotientMajorant p

private theorem sheet_identity :
    (fun epsilon : ℝ =>
      (periodicExplicitGaussianCellMass epsilon 0 -
        explicitFirstOrderEvidenceCoefficient * epsilon ^ 1) / epsilon ^ (1 + 1))
      =ᶠ[𝓝[>] (0 : ℝ)]
    (fun epsilon => ∫ p : ℝ × ℝ, sheetScaledQuotient epsilon p ∂volume) := by
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hpos : 0 < epsilon := hepsilon
  rw [periodicExplicitGaussianCellMass_eq_P1Cell,
    show periodicTubeCell 0 0 = periodicSheetTube by rfl,
    periodicSheetTube_integral_eq_epsilon_mul_periodicSheetRescaledDensity hpos]
  simp only [sheetScaledQuotient, integral_const_mul, explicitFirstOrderEvidenceCoefficient,
    pow_one, one_add_one_eq_two]
  rw [integral_sheetDifferenceQuotient_eq hpos]
  field_simp [ne_of_gt hpos]
  simp only [C]
  ring

private theorem sheet_meas : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
    AEStronglyMeasurable (sheetScaledQuotient epsilon) volume := by
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hpos : 0 < epsilon := hepsilon
  exact (((integrable_periodicSheetRescaledDensity hpos).sub
    integrable_periodicSheetRescaledLimitDensity).div_const epsilon).aestronglyMeasurable.const_mul C

private theorem sheet_bound : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
    ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)),
      ‖sheetScaledQuotient epsilon p‖ ≤ sheetScaledMajorant p := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)]
    with epsilon hepsilon hepsilon_one
  have hpos : 0 < epsilon := hepsilon
  exact Filter.Eventually.of_forall fun p => by
    unfold sheetScaledQuotient sheetScaledMajorant
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos C_pos]
    exact mul_le_mul_of_nonneg_left
      (sheetDifferenceQuotient_le_majorant hpos hepsilon_one p) C_pos.le

private theorem sheet_point : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)),
    Tendsto (fun epsilon => sheetScaledQuotient epsilon p)
      (𝓝[>] (0 : ℝ)) (𝓝 (sheetScaledVariation p)) := by
  exact Filter.Eventually.of_forall fun p =>
    (sheetDifferenceQuotient_tendsto p).const_mul C

private theorem isolated_identity :
    (fun epsilon : ℝ => explicitIsolatedUnionLikelihood epsilon / epsilon ^ (1 + 1))
      =ᶠ[𝓝[>] (0 : ℝ)]
    (fun epsilon => ∑' i : ℕ, isolatedScaledCellMass epsilon i) := by
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hpos : 0 < epsilon := hepsilon
  rw [explicitIsolatedUnionLikelihood_eq_tsum hpos]
  simp only [one_add_one_eq_two, div_eq_mul_inv]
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
  rw [mul_comm]
  rw [← hmass.tsum_mul_left ((epsilon ^ 2)⁻¹)]
  congr 1

/-- Concrete periodic instance of the strongest generic chart-and-series
criterion, with the actual Gaussian evidence and the explicit physical atlas. -/
theorem explicitPeriodic_twoTerm_from_strongChartCriterion :
    Tendsto (fun epsilon : ℝ =>
      (explicitFullGaussianEvidence epsilon -
        explicitFirstOrderEvidenceCoefficient * epsilon ^ 1 -
        ((∫ p : ℝ × ℝ, sheetScaledVariation p ∂volume) +
          ∑' i : ℕ, isolatedSecondOrderCoefficient i) * epsilon ^ (1 + 1)) /
          epsilon ^ (1 + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply twoTerm_of_chartVariation_and_countableDomination volume 1
    explicitFullGaussianEvidence
    (fun epsilon => periodicExplicitGaussianCellMass epsilon 0)
    explicitIsolatedUnionLikelihood explicitCemeteryGaussianLikelihood
    explicitFirstOrderEvidenceCoefficient
    sheetScaledQuotient sheetScaledVariation sheetScaledMajorant
    isolatedScaledCellMass isolatedSecondOrderCoefficient isolatedAggregateMajorant
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact explicitFullGaussianEvidence_eq_threePieces hepsilon
  · exact sheet_identity
  · exact sheet_meas
  · exact sheet_bound
  · exact integrable_sheetQuotientMajorant.const_mul C
  · exact sheet_point
  · exact isolated_identity
  · exact summable_isolatedAggregateMajorant
  · exact isolatedScaledCellMass_tendsto
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    intro i
    dsimp
    apply le_trans ?_ (isolatedScaledCellMass_le_majorant hepsilon i)
    · exact le_of_eq (abs_of_nonneg (isolatedScaledCellMass_nonneg hepsilon i))
  · simpa only [one_add_one_eq_two] using
      explicitCemeteryGaussianLikelihood_secondOrder_tendsto_zero

theorem sheetScaledVariation_integral_eq_zero :
    (∫ p : ℝ × ℝ, sheetScaledVariation p ∂volume) = 0 := by
  simp [sheetScaledVariation, integral_const_mul, integral_sheetFirstVariation_eq_zero]

/-- The strong generic criterion recovers the existing concrete coefficient
without an extra chart coefficient or an assumed full expansion. -/
theorem explicitPeriodic_twoTerm_exactCoefficient_from_strongChartCriterion :
    Tendsto (fun epsilon : ℝ =>
      (explicitFullGaussianEvidence epsilon -
        explicitFirstOrderEvidenceCoefficient * epsilon -
        isolatedSecondOrderTotalCoefficient * epsilon ^ 2) / epsilon ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa [sheetScaledVariation_integral_eq_zero,
    isolatedSecondOrderTotalCoefficient] using
    explicitPeriodic_twoTerm_from_strongChartCriterion

#print axioms VPSP.N2PeriodicExplicitStrongChartCriterionInstance20260927.explicitPeriodic_twoTerm_exactCoefficient_from_strongChartCriterion

end
end VPSP.N2PeriodicExplicitStrongChartCriterionInstance20260927
