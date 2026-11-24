import Research.NoiseSelectedRectification.R7PhysicalOmittedTailEquation49Composition20260923
import Research.NoiseSelectedRectification.R7CriticalLogTailEndpointComposition20260923
import Research.NoiseSelectedRectification.R7CriticalNormalizerConvergenceAtom

/-!
# R7 literal selected-root posterior tail endpoint

This module instantiates the scalar critical tail in the *actual normalized
physical posterior*.  It proves the exact omitted physical-head probability,
not a TV statement: identifying the separately normalized head candidate's
common-reference `L¹` distance remains a separate density calculation.
-/

namespace VPSP.R7SelectedRootPhysicalPosteriorTailEndpoint20260923

open Filter MeasureTheory Set Topology
open scoped ENNReal
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7NormalizedFiniteWindowTransport20260923
open VPSP.R7SelectedRootPhysicalHeadCandidate20260923
open VPSP.R7SelectedRootPhysicalOmittedTailSet20260923
open VPSP.R7PhysicalOmittedTailEquation49Composition20260923
open VPSP.R7PhysicalNormalizerPhaseBridge20260918
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7CriticalLogTailEndpointComposition20260923
open VPSP.R7LogTailScalarPhaseFactorization
open VPSP.R7CriticalUniformTailMassAtom
open VPSP.R7CriticalNormalizerConvergenceAtom
noncomputable section

/-- The scalar equation-(49) normalizer is positive because it is exactly the
positive physical normalizer after removing its positive physical prefactor. -/
lemma scalarEquation49K_pos_from_physical (L beta : ℝ) :
    0 < scalarEquation49K L beta := by
  have h := scalarPhysicalIteratedNormalizer_pos L beta
  rw [scalarPhysicalIteratedNormalizer_eq_exp_neg_scale_mul_K] at h
  rcases (mul_pos_iff.mp h) with hpos | hneg
  · exact hpos.2
  · exfalso
    have : 0 < Real.exp (-L) / Real.sqrt (2 * Real.pi) := by positivity
    linarith [hneg.1]

/-- The literal normalized posterior mass omitted by a selected-root head is
its raw omitted mass divided by the checked physical normalizer. -/
theorem scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_eq_raw_div_normalizer
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    (scalarPhysicalPosteriorMeasure L beta
      (r7SelectedRootPhysicalHead T n)ᶜ).toReal =
      (scalarPhysicalRawMeasure L beta
        (r7SelectedRootPhysicalHead T n)ᶜ).toReal /
        scalarPhysicalIteratedNormalizer L beta := by
  rw [scalarPhysicalPosteriorMeasure_eq_normalizerInv_smul_raw,
    Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul]
  unfold r7PhysicalNormalizerInv
  rw [ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (scalarPhysicalIteratedNormalizer_pos L beta).le]
  ring

/-- At the critical exponent, the actual omitted physical posterior mass is
exactly the equation-(49) post-root tail divided by its scalar normalizer.
The equality includes the physical Gaussian prefactor and both square branches
through the upstream raw-tail theorem. -/
theorem scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_eq_criticalPostRootTail_div_K
    (T : ℕ → ℝ) (n : ℕ) (hT : 0 ≤ T n) :
    (scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2)
      (r7SelectedRootPhysicalHead T n)ᶜ).toReal =
      criticalPostRootTailMass n T /
        scalarEquation49K (n : ℝ) ((1 : ℝ) / 2) := by
  rw [scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_eq_raw_div_normalizer]
  rw [scalarPhysicalRawMeasure_selectedRootHead_compl_toReal_eq_equation49Tail
    (n : ℝ) ((1 : ℝ) / 2) T n hT]
  rw [scalarPhysicalIteratedNormalizer_eq_exp_neg_scale_mul_K]
  unfold criticalPostRootTailMass
  have htail :
      (∫ t in Ioi (0 : ℝ), t ^ (-((1 : ℝ) / 2)) *
          (if T n < t then (1 + t) ^ (-((1 : ℝ) / 2)) *
            scalarEquation49SoftCutoff (scalarLogTailPhase (n : ℝ) ((1 : ℝ) / 2) (Real.sqrt t))
          else 0)) =
        ∫ t in Ioi (T n), criticalActualIntegrand (n : ℝ) t := by
    have hfun : (fun t : ℝ => t ^ (-((1 : ℝ) / 2)) *
          (if T n < t then (1 + t) ^ (-((1 : ℝ) / 2)) *
            scalarEquation49SoftCutoff (scalarLogTailPhase (n : ℝ) ((1 : ℝ) / 2) (Real.sqrt t))
          else 0)) =
        (Ioi (T n)).indicator (criticalActualIntegrand (n : ℝ)) := by
      funext t
      by_cases ht : T n < t
      · rw [Set.indicator_of_mem (show t ∈ Ioi (T n) from ht)]
        unfold criticalActualIntegrand scalarEquation49Weight
        simp [ht]
        ring
      · rw [Set.indicator_of_notMem (show t ∉ Ioi (T n) from ht)]
        simp [ht]
    rw [hfun, setIntegral_indicator measurableSet_Ioi]
    rw [show Ioi (0 : ℝ) ∩ Ioi (T n) = Ioi (T n) by
      ext t
      simp only [mem_inter_iff, mem_Ioi]
      constructor
      · rintro ⟨_, ht⟩
        exact ht
      · intro ht
        exact ⟨lt_of_le_of_lt hT ht, ht⟩]
  rw [htail]
  have hpref : Real.exp (-(n : ℝ)) / Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  field_simp [hpref]

/-- The literal physical posterior omitted-head probability is nonnegative. -/
theorem scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_nonneg
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    0 ≤ (scalarPhysicalPosteriorMeasure L beta
      (r7SelectedRootPhysicalHead T n)ᶜ).toReal :=
  ENNReal.toReal_nonneg

/-- Along selected critical roots, the scalar normalizer is eventually at
least one.  This is derived from the proved logarithmic lower bracket, rather
than postulated as a normalizer convention. -/
theorem eventually_one_le_scalarEquation49K_critical
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ scalarEquation49K (n : ℝ) ((1 : ℝ) / 2) := by
  have hscale : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hlog : Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hscale
  filter_upwards [eventually_K_div_ge_neg_two T hT_nonneg hroot,
    hlog.eventually (eventually_ge_atTop (3 : ℝ))] with n hK hlogn
  linarith

/-- The actual omitted physical posterior mass tends to zero along the
selected critical roots.  This is a literal posterior-set statement, obtained
by combining the normalized physical tail identity with the scalar tail decay.
It still does not identify the separately normalized head candidate's `L¹` or
TV distance. -/
theorem tendsto_scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_zero
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      (scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2)
        (r7SelectedRootPhysicalHead T n)ᶜ).toReal) atTop (𝓝 0) := by
  have htail : Tendsto (fun n : ℕ => criticalPostRootTailMass n T) atTop (𝓝 0) := by
    simpa [criticalPostRootTailMass] using
      VPSP.R7CriticalTailDecayAtom.tendsto_criticalActualIntegrand_tail_nat_atTop_zero
        T hT_nonneg hroot
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
  · exact Filter.Eventually.of_forall (fun n =>
      scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_nonneg
        (n : ℝ) ((1 : ℝ) / 2) T n)
  · filter_upwards [eventually_one_le_scalarEquation49K_critical T hT_nonneg hroot] with n hK
    let p := (scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2)
      (r7SelectedRootPhysicalHead T n)ᶜ).toReal
    let K := scalarEquation49K (n : ℝ) ((1 : ℝ) / 2)
    let tail := criticalPostRootTailMass n T
    have hp : 0 ≤ p := scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_nonneg
      (n : ℝ) ((1 : ℝ) / 2) T n
    have hKpos : 0 < K := scalarEquation49K_pos_from_physical (n : ℝ) ((1 : ℝ) / 2)
    have heq : p = tail / K :=
      scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_eq_criticalPostRootTail_div_K
        T n (hT_nonneg n)
    have htail_nonneg : 0 ≤ tail := by
      calc
        0 ≤ p * K := mul_nonneg hp hKpos.le
        _ = (tail / K) * K := by rw [← heq]
        _ = tail := div_mul_cancel₀ tail (ne_of_gt hKpos)
    rw [show (scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2)
        (r7SelectedRootPhysicalHead T n)ᶜ).toReal = p by rfl, heq]
    exact (div_le_iff₀ hKpos).mpr (by nlinarith)

end
end VPSP.R7SelectedRootPhysicalPosteriorTailEndpoint20260923

#print axioms VPSP.R7SelectedRootPhysicalPosteriorTailEndpoint20260923.scalarEquation49K_pos_from_physical
#print axioms VPSP.R7SelectedRootPhysicalPosteriorTailEndpoint20260923.scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_eq_raw_div_normalizer
#print axioms VPSP.R7SelectedRootPhysicalPosteriorTailEndpoint20260923.scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_eq_criticalPostRootTail_div_K
#print axioms VPSP.R7SelectedRootPhysicalPosteriorTailEndpoint20260923.scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_nonneg
#print axioms VPSP.R7SelectedRootPhysicalPosteriorTailEndpoint20260923.eventually_one_le_scalarEquation49K_critical
#print axioms VPSP.R7SelectedRootPhysicalPosteriorTailEndpoint20260923.tendsto_scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_zero
