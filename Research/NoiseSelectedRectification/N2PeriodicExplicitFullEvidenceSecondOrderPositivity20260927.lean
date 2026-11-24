import Research.NoiseSelectedRectification.N2PeriodicExplicitFullEvidenceSecondOrder20260927

/-! Nondegeneracy of both exact full-evidence coefficients. -/

namespace VPSP.N2PeriodicExplicitFullEvidenceSecondOrderPositivity20260927

open Filter MeasureTheory Topology
open VPSP.N2PeriodicExplicitFullEvidenceSecondOrder20260927
open VPSP.N2PeriodicExplicitIsolatedAggregateSecondOrder20260927
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.P2NSRSGaussianDensityPrior

noncomputable section

theorem explicitFirstOrderEvidenceCoefficient_pos :
    0 < explicitFirstOrderEvidenceCoefficient := by
  unfold explicitFirstOrderEvidenceCoefficient
  exact mul_pos (standardGaussianNormalizingConstant_pos 2)
    periodicSheetRescaledLimitDensity_integral_pos

theorem isolatedSecondOrderCoefficient_pos (i : ℕ) :
    0 < isolatedSecondOrderCoefficient i := by
  unfold isolatedSecondOrderCoefficient
  positivity

theorem isolatedSecondOrderTotalCoefficient_pos :
    0 < isolatedSecondOrderTotalCoefficient := by
  unfold isolatedSecondOrderTotalCoefficient
  exact summable_isolatedSecondOrderCoefficient.tsum_pos
    isolatedSecondOrderCoefficient_nonneg 0 (isolatedSecondOrderCoefficient_pos 0)

theorem explicitFullGaussianEvidence_secondOrder_coefficients_pos :
    0 < explicitFirstOrderEvidenceCoefficient ∧
      0 < isolatedSecondOrderTotalCoefficient :=
  ⟨explicitFirstOrderEvidenceCoefficient_pos,
    isolatedSecondOrderTotalCoefficient_pos⟩

theorem explicitFullGaussianEvidence_secondOrder_nonzero_coefficients :
    (0 < explicitFirstOrderEvidenceCoefficient ∧
      0 < isolatedSecondOrderTotalCoefficient) ∧
    Tendsto (fun epsilon : ℝ =>
      (explicitFullGaussianEvidence epsilon -
        explicitFirstOrderEvidenceCoefficient * epsilon -
          isolatedSecondOrderTotalCoefficient * epsilon ^ 2) / epsilon ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  ⟨explicitFullGaussianEvidence_secondOrder_coefficients_pos,
    explicitFullGaussianEvidence_secondOrder_remainder_tendsto_zero⟩

#print axioms VPSP.N2PeriodicExplicitFullEvidenceSecondOrderPositivity20260927.explicitFullGaussianEvidence_secondOrder_coefficients_pos
#print axioms VPSP.N2PeriodicExplicitFullEvidenceSecondOrderPositivity20260927.explicitFullGaussianEvidence_secondOrder_nonzero_coefficients

end
end VPSP.N2PeriodicExplicitFullEvidenceSecondOrderPositivity20260927
