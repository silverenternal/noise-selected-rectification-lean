import Research.NoiseSelectedRectification.R7PhysicalScaledNormalizerLimit20260919
import Research.NoiseSelectedRectification.R7CriticalTailDecayAtom

/-!
# R7 critical log-tail normalizer/tail endpoint composition

This file composes two already proved scalar, physical-coordinate facts along
selected critical roots: the scaled physical normalizer has the exact additive
`log 4` limit after subtraction of `log T_n`, and the *unnormalized* post-root
critical tail mass vanishes.  It does not identify that tail with a total
variation distance.  The final theorem supplies that implication only as an
explicit domination hypothesis.
-/

namespace VPSP.R7CriticalLogTailEndpointComposition20260923

open Filter MeasureTheory Set Topology
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7CriticalUniformTailMassAtom
open VPSP.R7CriticalTailDecayAtom
open VPSP.R7PhysicalScaledNormalizerLimit20260919
open VPSP.R7PhysicalNormalizerPhaseBridge20260918

noncomputable section

/-- The physical scalar critical normalizer after its exact exponential
rescaling, centered by the selected critical-root cutoff. -/
def centeredPhysicalCriticalNormalizer (n : ℕ) (T : ℕ → ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * Real.exp (n : ℝ)) *
      scalarPhysicalIteratedNormalizer (n : ℝ) ((1 : ℝ) / 2) -
    Real.log (T n)

/-- The actual post-root critical tail mass in the same scalar coordinate. -/
def criticalPostRootTailMass (n : ℕ) (T : ℕ → ℝ) : ℝ :=
  ∫ t in Ioi (T n), criticalActualIntegrand (n : ℝ) t

/-- The physical normalized-normalizer limit and actual tail vanishing hold
simultaneously along any selected escaping critical roots. -/
theorem tendsto_centeredPhysicalNormalizer_and_criticalPostRootTail
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hT_one : ∀ n, 1 ≤ T n)
    (hT_atTop : Tendsto T atTop atTop)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto
      (fun n : ℕ =>
        (centeredPhysicalCriticalNormalizer n T, criticalPostRootTailMass n T))
      atTop (𝓝 (Real.log 4, 0)) := by
  have hnormalizer : Tendsto (fun n : ℕ => centeredPhysicalCriticalNormalizer n T)
      atTop (𝓝 (Real.log 4)) := by
    simpa [centeredPhysicalCriticalNormalizer] using
      tendsto_scaled_scalarPhysicalIteratedNormalizer_sub_log_cutoff
        T hT_nonneg hT_one hT_atTop hroot
  have htail : Tendsto (fun n : ℕ => criticalPostRootTailMass n T)
      atTop (𝓝 0) := by
    simpa [criticalPostRootTailMass] using
      tendsto_criticalActualIntegrand_tail_nat_atTop_zero T hT_nonneg hroot
  exact hnormalizer.prodMk_nhds htail

/-- Conditional TV endpoint: an externally identified nonnegative TV error
vanishes when it is bounded by the actual post-root critical tail mass.

The domination is intentionally explicit.  The scalar R7 modules establish
vanishing of `criticalPostRootTailMass`; they do not prove that an arbitrary
physical posterior TV error is bounded by this quantity. -/
theorem tendsto_totalVariation_zero_of_le_criticalPostRootTail
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0)
    (totalVariation : ℕ → ℝ)
    (htv_nonneg : ∀ n, 0 ≤ totalVariation n)
    (htv_le_tail : ∀ n, totalVariation n ≤ criticalPostRootTailMass n T) :
    Tendsto totalVariation atTop (𝓝 0) := by
  have htail : Tendsto (fun n : ℕ => criticalPostRootTailMass n T)
      atTop (𝓝 0) := by
    simpa [criticalPostRootTailMass] using
      tendsto_criticalActualIntegrand_tail_nat_atTop_zero T hT_nonneg hroot
  apply squeeze_zero'
  · exact Filter.Eventually.of_forall htv_nonneg
  · exact Filter.Eventually.of_forall htv_le_tail
  · exact htail

/-- End-to-end conditional endpoint: the exact physical scalar normalizer
limit and a TV error controlled by the post-root tail converge jointly.
The assumption `htv_le_tail` is the missing physical TV bridge. -/
theorem tendsto_centeredPhysicalNormalizer_and_totalVariation
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hT_one : ∀ n, 1 ≤ T n)
    (hT_atTop : Tendsto T atTop atTop)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0)
    (totalVariation : ℕ → ℝ)
    (htv_nonneg : ∀ n, 0 ≤ totalVariation n)
    (htv_le_tail : ∀ n, totalVariation n ≤ criticalPostRootTailMass n T) :
    Tendsto
      (fun n : ℕ => (centeredPhysicalCriticalNormalizer n T, totalVariation n))
      atTop (𝓝 (Real.log 4, 0)) := by
  have hnormalizer : Tendsto (fun n : ℕ => centeredPhysicalCriticalNormalizer n T)
      atTop (𝓝 (Real.log 4)) := by
    simpa [centeredPhysicalCriticalNormalizer] using
      tendsto_scaled_scalarPhysicalIteratedNormalizer_sub_log_cutoff
        T hT_nonneg hT_one hT_atTop hroot
  have htv := tendsto_totalVariation_zero_of_le_criticalPostRootTail
    T hT_nonneg hroot totalVariation htv_nonneg htv_le_tail
  exact hnormalizer.prodMk_nhds htv

end
end VPSP.R7CriticalLogTailEndpointComposition20260923

#print axioms VPSP.R7CriticalLogTailEndpointComposition20260923.tendsto_centeredPhysicalNormalizer_and_criticalPostRootTail
#print axioms VPSP.R7CriticalLogTailEndpointComposition20260923.tendsto_totalVariation_zero_of_le_criticalPostRootTail
#print axioms VPSP.R7CriticalLogTailEndpointComposition20260923.tendsto_centeredPhysicalNormalizer_and_totalVariation
