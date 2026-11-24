import Mathlib

/-!
# Finite-head / uniform-tail assembly middleware

This is the abstract analytic assembly step for the second-stage route.  A
finite collection of cell observables has its limit cell-by-cell; an explicit
uniform remainder estimate (including the target-side tail) then upgrades the
finite-head limit to the full observable.  The remainder and common-head
conditions are hypotheses: this theorem does not manufacture allocation
limits or tail control.
-/
namespace VPSP.N2FiniteHeadCellAssembly20260925

open Filter Topology
open scoped BigOperators

noncomputable section

/-- Finite-head plus a common uniform tail gives convergence of the full
observable.  The two inequalities in `htail` deliberately use the same finite
head, so a caller must provide an actual common head (or a stronger majorant
from which it follows). -/
theorem tendsto_of_finset_cell_tendsto_of_common_uniform_tail
    {α β : Type*} [TopologicalSpace α] [PseudoMetricSpace β]
    [AddCommMonoid β] [ContinuousAdd β]
    {l : Filter α} (cell : ℕ → α → β) (cellLimit : ℕ → β)
    (full : α → β) (fullLimit : β)
    (hcell : ∀ i, Tendsto (cell i) l (𝓝 (cellLimit i)))
    (htail : ∀ ε : ℝ, 0 < ε →
      ∃ head : Finset ℕ,
        (∀ᶠ x in l,
          dist (full x) (head.sum (fun i => cell i x)) < ε) ∧
        dist fullLimit (head.sum (fun i => cellLimit i)) < ε) :
    Tendsto full l (𝓝 fullLimit) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨head, hfull, htarget⟩ := htail (ε / 3) (by linarith)
  have hhead : Tendsto (fun x => head.sum (fun i => cell i x)) l
      (𝓝 (head.sum (fun i => cellLimit i))) := by
    apply tendsto_finsetSum
    intro i hi
    exact hcell i
  have hhead_event : ∀ᶠ x in l,
      dist (head.sum (fun i => cell i x)) (head.sum (fun i => cellLimit i)) < ε / 3 := by
    exact (Metric.tendsto_nhds.mp hhead) (ε / 3) (by linarith)
  filter_upwards [hfull, hhead_event] with x hfx hhx
  have htarget' : dist (head.sum (fun i => cellLimit i)) fullLimit < ε / 3 := by
    simpa [dist_comm] using htarget
  have htri := dist_triangle4 (full x)
      (head.sum (fun i => cell i x))
      (head.sum (fun i => cellLimit i)) fullLimit
  linarith

/-- A convenient version where the cell limits are supplied only through the
finite-head sum limit.  This keeps the common-tail obligation visible while
allowing callers with an existing finite-head theorem to avoid rebuilding the
cellwise sum. -/
theorem tendsto_of_finset_head_tendsto_of_common_uniform_tail
    {α β : Type*} [TopologicalSpace α] [PseudoMetricSpace β]
    [AddCommMonoid β] [ContinuousAdd β]
    {l : Filter α} (headValue : Finset ℕ → α → β)
    (headLimit : Finset ℕ → β) (full : α → β) (fullLimit : β)
    (hhead : ∀ H, Tendsto (headValue H) l (𝓝 (headLimit H)))
    (htail : ∀ ε : ℝ, 0 < ε →
      ∃ H : Finset ℕ,
        (∀ᶠ x in l, dist (full x) (headValue H x) < ε) ∧
        dist fullLimit (headLimit H) < ε) :
    Tendsto full l (𝓝 fullLimit) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨H, hfull, htarget⟩ := htail (ε / 3) (by linarith)
  have hhead_event : ∀ᶠ x in l,
      dist (headValue H x) (headLimit H) < ε / 3 := by
    exact (Metric.tendsto_nhds.mp (hhead H)) (ε / 3) (by linarith)
  filter_upwards [hfull, hhead_event] with x hfx hhx
  have htarget' : dist (headLimit H) fullLimit < ε / 3 := by
    simpa [dist_comm] using htarget
  have htri := dist_triangle4 (full x) (headValue H x)
      (headLimit H) fullLimit
  linarith

end
end VPSP.N2FiniteHeadCellAssembly20260925

#print axioms VPSP.N2FiniteHeadCellAssembly20260925.tendsto_of_finset_cell_tendsto_of_common_uniform_tail
#print axioms VPSP.N2FiniteHeadCellAssembly20260925.tendsto_of_finset_head_tendsto_of_common_uniform_tail
