import Mathlib

/-!
Compact zero-fibre cores have a finite source head and a uniform normal
thickness inside that head, provided the raw sources form an open cover.
This is the geometric ingredient missing from a mere disjoint product budget.
-/

namespace VPSP.N2CommonFrameCompactCoreFiniteTube20260926

open Set Metric

variable {A T : Type*}
  [MetricSpace A] [TopologicalSpace T]

/-- A countable open cover of `{a0} × K` has a finite subcover that still
contains one uniform normal ball above the whole compact tangent core. -/
theorem exists_finite_head_uniform_normal_tube
    (U : ℕ → Set (A × T)) (hopen : ∀ n, IsOpen (U n))
    (K : Set T) (hK : IsCompact K) (a0 : A)
    (hcover : ({a0} : Set A) ×ˢ K ⊆ ⋃ n, U n) :
    ∃ head : Finset ℕ, ∃ δ : ℝ, 0 < δ ∧
      (ball a0 δ) ×ˢ K ⊆ ⋃ n ∈ head, U n := by
  let V : ℕ → Set T := fun n => (fun t => (a0, t)) ⁻¹' U n
  have hVopen : ∀ n, IsOpen (V n) := by
    intro n
    exact (hopen n).preimage (continuous_const.prodMk continuous_id)
  have hVcover : K ⊆ ⋃ n, V n := by
    intro t ht
    have h : (a0, t) ∈ ⋃ n, U n := hcover ⟨rfl, ht⟩
    simpa [V] using h
  obtain ⟨head, hhead⟩ := hK.elim_finite_subcover V hVopen hVcover
  let W : Set (A × T) := ⋃ n ∈ head, U n
  have hWopen : IsOpen W := isOpen_biUnion fun n _ => hopen n
  have hcore : ({a0} : Set A) ×ˢ K ⊆ W := by
    rintro ⟨a, t⟩ ⟨ha, ht⟩
    have h : (a0, t) ∈ W := by simpa [W, V] using hhead ht
    have ha' : a = a0 := by simpa using ha
    simpa [ha'] using h
  obtain ⟨N, T', hNopen, _hTopen, h0N, hKT, hNT⟩ :=
    generalized_tube_lemma isCompact_singleton hK hWopen hcore
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hNopen a0 (h0N (Set.mem_singleton a0))
  exact ⟨head, δ, hδ, fun p hp => hNT ⟨hball hp.1, hKT hp.2⟩⟩

omit [MetricSpace A] [TopologicalSpace T] in
/-- Any later disjoint cell avoids a tube already covered by the initial
selected head. This is the set-theoretic source of a uniform tail estimate. -/
theorem later_disjoint_cells_avoid_initial_tube
    (C : ℕ → Set (A × T))
    (hdis : Pairwise (Function.onFun Disjoint C))
    (N : ℕ) (S : Set (A × T))
    (hS : S ⊆ ⋃ k ∈ Finset.range N, C k) :
    (⋃ n ≥ N, C n) ⊆ Sᶜ := by
  intro p hp hSp
  rcases Set.mem_iUnion.mp hp with ⟨n, hn⟩
  rcases Set.mem_iUnion.mp hn with ⟨hnge, hncell⟩
  rcases Set.mem_iUnion.mp (hS hSp) with ⟨k, hk⟩
  rcases Set.mem_iUnion.mp hk with ⟨hkrange, hkcell⟩
  have hkn : k < N := Finset.mem_range.mp hkrange
  exact Set.disjoint_left.mp (hdis (by omega : n ≠ k)) hncell hkcell

end VPSP.N2CommonFrameCompactCoreFiniteTube20260926

#print axioms VPSP.N2CommonFrameCompactCoreFiniteTube20260926.exists_finite_head_uniform_normal_tube
#print axioms VPSP.N2CommonFrameCompactCoreFiniteTube20260926.later_disjoint_cells_avoid_initial_tube
