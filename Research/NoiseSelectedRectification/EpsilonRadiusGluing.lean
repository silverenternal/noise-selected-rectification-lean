import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Epsilon--radius gluing

This is the abstract truncation principle used by the terminal posterior
argument.  One first chooses a large *fixed* radius so that the tail is
small, and only then sends the noise scale to zero.  Keeping those two
quantifiers in this order prevents the invalid use of fixed-window dominated
convergence on a growing window.
-/

namespace VPSP.EpsilonRadiusGluing

open Filter Metric Topology

variable {E : Type*} [NormedAddCommGroup E]

/-- A fixed-radius local limit and a radius-only tail bound glue to a full
limit.  The statement is deliberately filter-generic: the OU application
uses `nhdsWithin 0 (Set.Ioi 0)`. -/
theorem tendsto_zero_of_fixed_radius_local_and_tail
    {l : Filter ℝ} {full : ℝ → E} {localPart : ℝ → ℝ → E}
    {tail : ℝ → ℝ}
    (hlocal : ∀ R : ℝ, 0 ≤ R →
      Tendsto (fun ε => localPart ε R) l (nhds 0))
    (htail : Tendsto tail atTop (nhds 0))
    (htail_nonneg : ∀ R : ℝ, 0 ≤ tail R)
    (hbound : ∀ R : ℝ, 0 ≤ R → ∀ᶠ ε in l,
      ‖full ε‖ ≤ ‖localPart ε R‖ + tail R) :
    Tendsto full l (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hhalf : 0 < η / 2 := half_pos hη
  have htail_event : ∀ᶠ R in atTop, dist (tail R) 0 < η / 2 :=
    (Metric.tendsto_nhds.mp htail) (η / 2) hhalf
  have hnonneg_event : ∀ᶠ R : ℝ in atTop, 0 ≤ R := eventually_ge_atTop 0
  rcases (htail_event.and hnonneg_event).exists with ⟨R, hR, hR0⟩
  have htail_small : tail R < η / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (htail_nonneg R)] using hR
  have hlocal_event : ∀ᶠ ε in l, dist (localPart ε R) 0 < η / 2 :=
    (Metric.tendsto_nhds.mp (hlocal R hR0)) (η / 2) hhalf
  filter_upwards [hbound R hR0, hlocal_event] with ε hfull hloc
  have hloc_norm : ‖localPart ε R‖ < η / 2 := by
    simpa [dist_eq_norm] using hloc
  calc
    dist (full ε) 0 = ‖full ε‖ := dist_zero_right _
    _ ≤ ‖localPart ε R‖ + tail R := hfull
    _ < η := by linarith

end VPSP.EpsilonRadiusGluing

#print axioms VPSP.EpsilonRadiusGluing.tendsto_zero_of_fixed_radius_local_and_tail
