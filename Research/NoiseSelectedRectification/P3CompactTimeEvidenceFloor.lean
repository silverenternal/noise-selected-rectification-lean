import Research.NoiseSelectedRectification.P3FiniteNoiseProbabilityCurve
import Mathlib.Topology.Order.Compact

namespace VPSP.P3CompactTimeEvidenceFloor

open Filter Topology MeasureTheory Set
open VPSP.P3FiniteNoiseCenteredSource VPSP.P3FiniteNoiseEnergyDomination
open VPSP.P3FiniteNoiseProbabilityCurve

noncomputable section

variable {X : Type*} [MeasurableSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]
  (E : ℝ → X → ℝ) (hEm : ∀ t, Measurable (E t))
  (hEn : ∀ t x, 0 ≤ E t x)
  (hEt : ∀ x, Continuous (fun t => E t x))

include hEm hEn hEt

/-- Continuity of actual evidence uses only measurable space structure in X;
the time variable is continuous and the likelihood is bounded by one. -/
theorem continuous_evidence (ε : ℝ) :
    Continuous (fun t => ∫ x, timeEnergyLikelihood E ε t x ∂μ) := by
  apply continuous_of_dominated
    (fun t => (measurable_likelihood E hEm ε t).aestronglyMeasurable)
    (bound := fun _ => (1 : ℝ))
  · intro t
    exact Eventually.of_forall (fun x => norm_timeEnergyLikelihood_le_one (hEn t x))
  · exact integrable_const _
  · exact Eventually.of_forall (fun x =>
      Real.continuous_exp.comp ((hEt x).neg.div_const _))

/-- The actual evidence has a strictly positive floor on every compact time
set at fixed noise. The floor is derived, not assumed. -/
theorem exists_pos_evidence_floor (ε : ℝ) (T : Set ℝ) (hT : IsCompact T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ T, δ ≤ ∫ x, timeEnergyLikelihood E ε t x ∂μ := by
  by_cases hne : T.Nonempty
  · obtain ⟨t0, ht0, hmin⟩ := hT.exists_isMinOn hne
      (continuous_evidence μ E hEm hEn hEt ε).continuousOn
    exact ⟨_, evidence_pos μ E hEm hEn ε t0, fun t ht => hmin ht⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    intro t ht
    exact (hne ⟨t, ht⟩).elim

/-- The normalized likelihood is uniformly bounded on a compact time set.
This finite constant depends on the fixed noise and the selected time set. -/
theorem exists_normalizedWeight_bound (ε : ℝ) (T : Set ℝ) (hT : IsCompact T) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ T, ∀ x, 0 ≤ normalizedWeight μ E ε t x ∧
      normalizedWeight μ E ε t x ≤ C := by
  obtain ⟨δ, hδ, hfloor⟩ := exists_pos_evidence_floor μ E hEm hEn hEt ε T hT
  refine ⟨1 / δ, one_div_pos.mpr hδ, ?_⟩
  intro t ht x
  refine ⟨normalizedWeight_nonneg μ E hEm hEn ε t x, ?_⟩
  unfold normalizedWeight
  calc
    timeEnergyLikelihood E ε t x / (∫ z, timeEnergyLikelihood E ε t z ∂μ)
        ≤ 1 / (∫ z, timeEnergyLikelihood E ε t z ∂μ) := by
      apply div_le_div_of_nonneg_right _ (evidence_pos μ E hEm hEn ε t).le
      exact (le_abs_self _).trans (norm_timeEnergyLikelihood_le_one (hEn t x))
    _ ≤ 1 / δ := one_div_le_one_div_of_le hδ (hfloor t ht)

end
end VPSP.P3CompactTimeEvidenceFloor

#print axioms VPSP.P3CompactTimeEvidenceFloor.continuous_evidence
#print axioms VPSP.P3CompactTimeEvidenceFloor.exists_pos_evidence_floor
#print axioms VPSP.P3CompactTimeEvidenceFloor.exists_normalizedWeight_bound
