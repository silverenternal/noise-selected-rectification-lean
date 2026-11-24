import Research.NoiseSelectedRectification.N2FiniteHeadCellAssembly20260925

/-! A converse finite-head principle: once the full mass and the series of
cell limits are independently identified with the same coefficient, no
mass can escape to later indices. This does not produce either limit. -/

namespace VPSP.N2MassConservationFiniteHeadTail20260927

open Filter Topology
open scoped BigOperators

noncomputable section

/-- Equality of the full limiting mass with the sum of fixed-cell limits
forces an eventual common finite-head tail. The conclusion compares the
actual full mass with the same finite head at every noise parameter. -/
theorem exists_eventual_finiteHead_error_lt_of_mass_conservation
    {α : Type*} [TopologicalSpace α] (l : Filter α)
    (cell : ℕ → α → ℝ) (full : α → ℝ)
    (charge : ℕ → ℝ) (L : ℝ)
    (hfull : Tendsto full l (𝓝 L))
    (hcell : ∀ n, Tendsto (cell n) l (𝓝 (charge n)))
    (hcharge : HasSum charge L)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ᶠ x in l,
      full x - ∑ n ∈ Finset.range N, cell n x < δ := by
  have hsum : Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.range N, charge n) atTop (𝓝 L) := by
    simpa only [hcharge.tsum_eq] using hcharge.summable.tendsto_sum_tsum_nat
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp hsum) (δ / 2) (by linarith))
  refine ⟨N, ?_⟩
  have hhead : Tendsto (fun x =>
      ∑ n ∈ Finset.range N, cell n x) l
      (𝓝 (∑ n ∈ Finset.range N, charge n)) := by
    apply tendsto_finsetSum
    intro n hn
    exact hcell n
  have htail := hfull.sub hhead
  have htarget : L - ∑ n ∈ Finset.range N, charge n < δ / 2 := by
    have hh := hN N (le_refl N)
    rw [Real.dist_eq] at hh
    linarith [(abs_lt.mp hh).1]
  have hevent := (Metric.tendsto_nhds.mp htail) (δ / 2) (by linarith)
  filter_upwards [hevent] with x hx
  rw [Real.dist_eq] at hx
  have hupper := (abs_lt.mp hx).2
  linarith

/-- The same mass-conservation hypotheses actually give an absolute
finite-head error bound, without assuming pointwise nonnegativity. -/
theorem exists_eventual_finiteHead_dist_lt_of_mass_conservation
    {α : Type*} [TopologicalSpace α] (l : Filter α)
    (cell : ℕ → α → ℝ) (full : α → ℝ)
    (charge : ℕ → ℝ) (L : ℝ)
    (hfull : Tendsto full l (𝓝 L))
    (hcell : ∀ n, Tendsto (cell n) l (𝓝 (charge n)))
    (hcharge : HasSum charge L)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ᶠ x in l,
      dist (full x) (∑ n ∈ Finset.range N, cell n x) < δ := by
  have hsum : Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.range N, charge n) atTop (𝓝 L) := by
    simpa only [hcharge.tsum_eq] using hcharge.summable.tendsto_sum_tsum_nat
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp hsum) (δ / 2) (by linarith))
  refine ⟨N, ?_⟩
  have hhead : Tendsto (fun x =>
      ∑ n ∈ Finset.range N, cell n x) l
      (𝓝 (∑ n ∈ Finset.range N, charge n)) := by
    apply tendsto_finsetSum
    intro n hn
    exact hcell n
  have htail := hfull.sub hhead
  have htarget : dist (L - ∑ n ∈ Finset.range N, charge n) 0 < δ / 2 := by
    have hh := hN N (le_refl N)
    simpa [Real.dist_eq, abs_sub_comm] using hh
  have hevent := (Metric.tendsto_nhds.mp htail) (δ / 2) (by linarith)
  filter_upwards [hevent] with x hx
  have htri := dist_triangle
    (full x - ∑ n ∈ Finset.range N, cell n x)
    (L - ∑ n ∈ Finset.range N, charge n) 0
  have hdist : dist (full x) (∑ n ∈ Finset.range N, cell n x) =
      dist (full x - ∑ n ∈ Finset.range N, cell n x) 0 := by
    simp [Real.dist_eq]
  rw [hdist]
  linarith

/-- A unit mass that moves to a later index at each parameter. Every fixed
cell tends to zero, while the full countable mass stays one. -/
def escapingCell (n k : ℕ) : ℝ := if n = k then 1 else 0

theorem escapingCell_fixed_tendsto_zero (n : ℕ) :
    Tendsto (escapingCell n) atTop (𝓝 0) := by
  have hev : (escapingCell n) =ᶠ[atTop] (fun _ => (0 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (n + 1)] with k hk
    simp [escapingCell, Nat.ne_of_lt (lt_of_lt_of_le (Nat.lt_succ_self n) hk)]
  exact tendsto_const_nhds.congr' hev.symm

theorem escapingCell_tsum_eq_one (k : ℕ) :
    (∑' n, escapingCell n k) = 1 := by
  simp [escapingCell]

theorem escapingCell_finiteHead_eventually_zero (N : ℕ) :
    ∀ᶠ k : ℕ in atTop,
      (∑ n ∈ Finset.range N, escapingCell n k) = 0 := by
  filter_upwards [eventually_ge_atTop N] with k hk
  apply Finset.sum_eq_zero
  intro n hn
  have hnk : n < k := (Finset.mem_range.mp hn).trans_le hk
  simp [escapingCell, Nat.ne_of_lt hnk]

/-- The coefficient-sum equality in the mass-conservation theorem is
essential: fixed-cell limits alone cannot prevent index escape. -/
theorem escapingCell_no_common_half_error (N : ℕ) :
    ¬ (∀ᶠ k : ℕ in atTop,
      dist (∑' n, escapingCell n k)
        (∑ n ∈ Finset.range N, escapingCell n k) < (1 / 2 : ℝ)) := by
  intro h
  obtain ⟨k, hk, hhead⟩ := (h.and (escapingCell_finiteHead_eventually_zero N)).exists
  rw [escapingCell_tsum_eq_one, hhead] at hk
  norm_num at hk

end
end VPSP.N2MassConservationFiniteHeadTail20260927

#print axioms VPSP.N2MassConservationFiniteHeadTail20260927.exists_eventual_finiteHead_error_lt_of_mass_conservation
#print axioms VPSP.N2MassConservationFiniteHeadTail20260927.exists_eventual_finiteHead_dist_lt_of_mass_conservation
#print axioms VPSP.N2MassConservationFiniteHeadTail20260927.escapingCell_fixed_tendsto_zero
#print axioms VPSP.N2MassConservationFiniteHeadTail20260927.escapingCell_tsum_eq_one
#print axioms VPSP.N2MassConservationFiniteHeadTail20260927.escapingCell_no_common_half_error
