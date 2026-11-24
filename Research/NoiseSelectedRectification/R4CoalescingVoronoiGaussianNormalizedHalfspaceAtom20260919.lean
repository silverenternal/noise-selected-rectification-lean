import Research.NoiseSelectedRectification.R4CoalescingVoronoiGaussianHalfspaceMassAtom20260919
import Research.NoiseSelectedRectification.R4BranchAdaptedWeightedGaussianProbabilityBridge
import Research.NoiseSelectedRectification.R4BranchAdaptedWeightedGaussianLowerMassAtom20260919

/-!
# Fixed-scale normalized half-space branch masses

The exact Voronoi half-space split survives literal normalization: the two
normalized branch masses add to one.  This is a fixed-scale probability atom;
it does not assert a moving-scale limit or an NSR-S identification.
-/

namespace VPSP.R4CoalescingVoronoiGaussianNormalizedHalfspaceAtom

noncomputable section

open MeasureTheory Set
open VPSP.R4CoalescingVoronoiGaussianHalfspaceMassAtom
open VPSP.R4BranchAdaptedWeightedGaussianMassBoundsAtom
open VPSP.R4BranchAdaptedWeightedGaussianLowerMassAtom
open VPSP.R4BranchAdaptedWeightedGaussianProbabilityBridge

/-- After literal normalization, the two Voronoi half-space masses add exactly
    to one under the positive contact-floor hypotheses. -/
theorem normalized_weightedNearestGaussian_halfspace_mass_adds_to_one
    {ρ : ℝ → ℝ} {δ σ l μ M : ℝ}
    (hσ : 0 < σ) (hl : 0 < l) (hμ : 0 < μ)
    (h0lo : μ ≤ ρ 0) (hllo : μ ≤ ρ (δ * l))
    (h0M : ρ 0 ≤ M) (hlM : ρ (δ * l) ≤ M) :
    (∫ y in Iic (l / 2), normalizedWeightedNearestGaussianEnvelope ρ δ σ l y) +
        (∫ y in Ioi (l / 2), normalizedWeightedNearestGaussianEnvelope ρ δ σ l y) = 1 := by
  have h0 : 0 ≤ ρ 0 := le_trans hμ.le h0lo
  have hlw : 0 ≤ ρ (δ * l) := le_trans hμ.le hllo
  have hbase : 0 < Real.sqrt (Real.pi / (1 / (2 * σ ^ 2))) := by positivity
  have hZ : 0 < ∫ y : ℝ, weightedNearestGaussianEnvelope ρ δ σ l y := by
    exact lt_of_lt_of_le (mul_pos hμ hbase)
      (integral_weightedNearestGaussianEnvelope_lower hσ hμ h0lo hllo h0M hlM)
  have hZi : (∫ y : ℝ, weightedNearestGaussianEnvelope ρ δ σ l y) ≠ 0 := ne_of_gt hZ
  have hInt : Integrable (fun y : ℝ => weightedNearestGaussianEnvelope ρ δ σ l y) volume :=
    integrable_weightedNearestGaussianEnvelope hσ h0 hlw h0M hlM
  have hsplit :
      (∫ y : ℝ, weightedNearestGaussianEnvelope ρ δ σ l y) =
        (∫ y in Iic (l / 2), weightedNearestGaussianEnvelope ρ δ σ l y) +
          (∫ y in Ioi (l / 2), weightedNearestGaussianEnvelope ρ δ σ l y) := by
    rw [← setIntegral_univ, ← Iic_union_Ioi]
    rw [setIntegral_union (Set.disjoint_left.2 (by
      intro y hy hyl
      change y ≤ l / 2 at hy
      change l / 2 < y at hyl
      exact (not_lt_of_ge hy) hyl)) measurableSet_Ioi]
    · exact (hInt.integrableOn)
    · exact hInt.integrableOn

  have hsplit' :
      (∫ y : ℝ, weightedNearestGaussianEnvelope ρ δ σ l y) =
        (∫ y in Iic (l * 2⁻¹), weightedNearestGaussianEnvelope ρ δ σ l y) +
          (∫ y in Ioi (l * 2⁻¹), weightedNearestGaussianEnvelope ρ δ σ l y) := by
    simpa [div_eq_mul_inv] using hsplit
  unfold normalizedWeightedNearestGaussianEnvelope
  simp_rw [div_eq_mul_inv]
  rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const]
  rw [← add_mul]
  rw [← hsplit']
  field_simp [hZi]

#print axioms normalized_weightedNearestGaussian_halfspace_mass_adds_to_one

end
end VPSP.R4CoalescingVoronoiGaussianNormalizedHalfspaceAtom
