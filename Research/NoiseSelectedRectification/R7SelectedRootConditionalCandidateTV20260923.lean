import Research.NoiseSelectedRectification.R7SelectedRootPhysicalPosteriorTailEndpoint20260923
import Research.NoiseSelectedRectification.R7SelectedRootCriticalPositivity20260923
import Mathlib.Probability.ConditionalProbability

/-!
# R7 selected-root candidate as the actual conditional posterior

The separately normalised selected-root candidate is exactly the physical
posterior conditioned on the literal selected head.  This is a statement about
probability measures, not a common-density surrogate.
-/

namespace VPSP.R7SelectedRootConditionalCandidateTV20260923

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7NormalizedFiniteWindowTransport20260923
open VPSP.R7SelectedRootPhysicalHeadCandidate20260923
open VPSP.R7SelectedRootPhysicalPosteriorTailEndpoint20260923
noncomputable section

/-- The raw-head candidate is definitionally the raw physical law conditioned
on its literal selected head. -/
theorem r7SelectedRootPhysicalCandidateMeasure_eq_raw_cond
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    r7SelectedRootPhysicalCandidateMeasure L beta T n =
      (scalarPhysicalRawMeasure L beta)[|r7SelectedRootPhysicalHead T n] := by
  rfl

lemma r7PhysicalNormalizerInv_pos (L beta : ℝ) :
    0 < r7PhysicalNormalizerInv L beta := by
  unfold r7PhysicalNormalizerInv
  exact ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top

/-- Scaling a finite nonzero measure by the verified global normalizer does
not alter the conditional law on a positive selected head. -/
theorem raw_cond_eq_scalarPhysicalPosterior_cond_selectedRootHead
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hmass : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    (scalarPhysicalRawMeasure L beta)[|r7SelectedRootPhysicalHead T n] =
      (scalarPhysicalPosteriorMeasure L beta)[|r7SelectedRootPhysicalHead T n] := by
  ext s hs
  rw [cond_apply (measurableSet_r7SelectedRootPhysicalHead T n),
    cond_apply (measurableSet_r7SelectedRootPhysicalHead T n),
    scalarPhysicalPosteriorMeasure_eq_normalizerInv_smul_raw]
  simp only [Measure.smul_apply, smul_eq_mul]
  let c := r7PhysicalNormalizerInv L beta
  let a := scalarPhysicalRawMeasure L beta (r7SelectedRootPhysicalHead T n)
  let b := scalarPhysicalRawMeasure L beta (r7SelectedRootPhysicalHead T n ∩ s)
  change a⁻¹ * b = (c * a)⁻¹ * (c * b)
  have hc0 : c ≠ 0 := ne_of_gt (r7PhysicalNormalizerInv_pos L beta)
  have hctop : c ≠ ∞ := r7PhysicalNormalizerInv_ne_top L beta
  have ha0 : a ≠ 0 := by
    exact ne_of_gt hmass
  have hatop : a ≠ ∞ := by
    exact ne_of_lt (lt_of_le_of_lt (measure_mono (subset_univ _))
      (scalarPhysicalRawMeasure_isFinite L beta).measure_univ_lt_top)
  rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop)]
  rw [mul_mul_mul_comm, ENNReal.inv_mul_cancel hc0 hctop, one_mul]

/-- The candidate is exactly the actual physical posterior conditioned on the
literal selected-root head. -/
theorem r7SelectedRootPhysicalCandidateMeasure_eq_scalarPhysicalPosterior_cond
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hmass : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    r7SelectedRootPhysicalCandidateMeasure L beta T n =
      (scalarPhysicalPosteriorMeasure L beta)[|r7SelectedRootPhysicalHead T n] := by
  rw [r7SelectedRootPhysicalCandidateMeasure_eq_raw_cond]
  exact raw_cond_eq_scalarPhysicalPosterior_cond_selectedRootHead L beta T n hmass

/-- For a positive selected head, the candidate is a probability measure in
both its raw-normalised and posterior-conditional descriptions. -/
theorem r7SelectedRootPhysicalCandidateMeasure_isProbabilityMeasure
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hmass : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    IsProbabilityMeasure (r7SelectedRootPhysicalCandidateMeasure L beta T n) := by
  constructor
  exact r7SelectedRootPhysicalCandidateMeasure_univ L beta T n hmass

/-- At every positive critical-root cutoff, the separately normalised
candidate is literally the physical posterior conditional probability law. -/
theorem r7SelectedRootPhysicalCandidateMeasure_eq_criticalPosterior_cond
    (T : ℕ → ℝ) (n : ℕ)
    (hT_nonneg : ∀ k, 0 ≤ T k)
    (hroot : ∀ k : ℕ,
      VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase 1 (k : ℝ) ((1 : ℝ) / 2) (T k) = 0)
    (hn : 0 < n) :
    r7SelectedRootPhysicalCandidateMeasure (n : ℝ) ((1 : ℝ) / 2) T n =
      ProbabilityTheory.cond (scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2))
        (r7SelectedRootPhysicalHead T n) := by
  apply r7SelectedRootPhysicalCandidateMeasure_eq_scalarPhysicalPosterior_cond
  exact VPSP.R7SelectedRootCriticalPositivity20260923.critical_root_raw_head_mass_pos_of_nat_pos
    (n : ℝ) ((1 : ℝ) / 2) T hT_nonneg hroot hn

end
end VPSP.R7SelectedRootConditionalCandidateTV20260923

#print axioms VPSP.R7SelectedRootConditionalCandidateTV20260923.r7SelectedRootPhysicalCandidateMeasure_eq_raw_cond
#print axioms VPSP.R7SelectedRootConditionalCandidateTV20260923.raw_cond_eq_scalarPhysicalPosterior_cond_selectedRootHead
#print axioms VPSP.R7SelectedRootConditionalCandidateTV20260923.r7SelectedRootPhysicalCandidateMeasure_eq_scalarPhysicalPosterior_cond
#print axioms VPSP.R7SelectedRootConditionalCandidateTV20260923.r7SelectedRootPhysicalCandidateMeasure_isProbabilityMeasure
#print axioms VPSP.R7SelectedRootConditionalCandidateTV20260923.r7SelectedRootPhysicalCandidateMeasure_eq_criticalPosterior_cond
