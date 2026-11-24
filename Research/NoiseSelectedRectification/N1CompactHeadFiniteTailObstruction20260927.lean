import Research.NoiseSelectedRectification.GaussianSummableObstruction

/-!
# Finite-index tail does not imply a compact physical head

This is a minimal N1 gate obstruction.  The scalar masses form a summable
geometric series, so every finite-index complement has arbitrarily small
mass.  The associated physical points are nevertheless `n : ℝ`, whose full
range is unbounded and hence not compact.  Thus an intrinsic finite-head/tail
statement cannot by itself manufacture a compact physical head; a geometric
localization or tightness hypothesis is still required.
-/

namespace VPSP.N1CompactHeadFiniteTailObstruction20260927

open Filter Set Topology
open scoped BigOperators

noncomputable section

def escapingPoint (n : ℕ) : ℝ := n

def geometricMass (n : ℕ) : ℝ := (1 : ℝ) / 2 / 2 ^ n

theorem geometricMass_summable : Summable geometricMass := by
  convert summable_geometric_two' (1 : ℝ) using 1
  ext n
  rfl

theorem every_finite_physical_head_compact (s : Finset ℕ) :
    IsCompact (escapingPoint '' (s : Set ℕ)) := by
  exact (Set.Finite.image escapingPoint s.finite_toSet).isCompact

theorem geometric_mass_finite_complement_tends_zero :
    Tendsto
      (fun s : Finset ℕ => ∑' n : {n // n ∉ s}, geometricMass n)
      atTop (nhds 0) := by
  exact tendsto_tsum_compl_atTop_zero geometricMass

theorem geometric_mass_has_arbitrarily_small_finite_head_tail
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Finset ℕ, ∑' n : {n // n ∉ s}, geometricMass n < δ := by
  have hev : ∀ᶠ s : Finset ℕ in atTop,
      ∑' n : {n // n ∉ s}, geometricMass n < δ := by
    exact (tendsto_order.1 geometric_mass_finite_complement_tends_zero).2 δ hδ
  exact hev.exists

theorem escapingPoint_range_not_compact :
    ¬ IsCompact (Set.range escapingPoint) := by
  intro hcompact
  obtain ⟨r, hr⟩ := hcompact.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have hnrange : escapingPoint n ∈ Set.range escapingPoint := ⟨n, rfl⟩
  have hnball : escapingPoint n ∈ Metric.closedBall (0 : ℝ) r := hr hnrange
  have hdist : dist (escapingPoint n) (0 : ℝ) ≤ r :=
    (Metric.mem_closedBall).mp hnball
  have hnorm : ‖(n : ℝ)‖ ≤ r := by
    simpa [escapingPoint, dist_zero_right] using hdist
  have hnnonneg : (0 : ℝ) ≤ n := by positivity
  exact (not_lt_of_ge hnorm) (by simpa using hn)

/-- The exact obstruction package: every finite physical head is compact and
its geometric complement tail can be made arbitrarily small, while the full
physical range has no compact-head realization. -/
theorem finite_tail_does_not_supply_compact_physical_head :
    Summable geometricMass ∧
      (∀ δ : ℝ, 0 < δ → ∃ s : Finset ℕ,
        IsCompact (escapingPoint '' (s : Set ℕ)) ∧
          (∑' n : {n // n ∉ s}, geometricMass n) < δ) ∧
      ¬ IsCompact (Set.range escapingPoint) := by
  refine ⟨geometricMass_summable, ?_, escapingPoint_range_not_compact⟩
  intro δ hδ
  obtain ⟨s, hs⟩ := geometric_mass_has_arbitrarily_small_finite_head_tail hδ
  exact ⟨s, every_finite_physical_head_compact s, hs⟩

#print axioms geometricMass_summable
#print axioms every_finite_physical_head_compact
#print axioms geometric_mass_has_arbitrarily_small_finite_head_tail
#print axioms escapingPoint_range_not_compact
#print axioms finite_tail_does_not_supply_compact_physical_head

end
end VPSP.N1CompactHeadFiniteTailObstruction20260927
