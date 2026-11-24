import Mathlib.MeasureTheory.Measure.Restrict
namespace VPSP.P2LocalMeasureComparison
open MeasureTheory Set
open scoped ENNReal
noncomputable section

theorem measure_le_smul_of_countable_measurable_cover
    {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {S : Set α}
    (hS : MeasurableSet S) (U : ℕ → Set α) (hU : ∀ n, MeasurableSet (U n))
    (hcover : S ⊆ ⋃ n, U n) {c : ℝ≥0∞}
    (hlocal : ∀ n, ∀ B : Set α, MeasurableSet B → B ⊆ U n → μ B ≤ c * ν B) :
    μ S ≤ c * ν S := by
  classical
  let V : ℕ → Set α := fun n => U n \ ⋃ j < n, U j
  let B : ℕ → Set α := fun n => S ∩ V n
  have hV : ∀ n, MeasurableSet (V n) := by
    intro n; exact (hU n).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hU j)
  have hB : ∀ n, MeasurableSet (B n) := by intro n; exact hS.inter (hV n)
  have hdis : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    apply Set.disjoint_left.2
    intro z hzi hzj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hzj.2.2 (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hlt, hzi.2.1⟩⟩)
    · exact hzi.2.2 (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hgt, hzj.2.1⟩⟩)
  have hBi : ∀ n, B n ⊆ U n := by intro n z hz; exact hz.2.1
  have hlocalB : ∀ n, μ (B n) ≤ c * ν (B n) := by
    intro n; exact hlocal n (B n) (hB n) (hBi n)
  have hsumμ : μ (⋃ n, B n) = ∑' n, μ (B n) := measure_iUnion hdis hB
  have hsumν : ν (⋃ n, B n) = ∑' n, ν (B n) := measure_iUnion hdis hB
  have hsubset : S ⊆ ⋃ n, B n := by
    intro z hz
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hcover hz)
    let m := Nat.find (show ∃ k, z ∈ U k from ⟨n, hn⟩)
    have hm : z ∈ U m := Nat.find_spec (show ∃ k, z ∈ U k from ⟨n, hn⟩)
    have hnone : ∀ j < m, z ∉ U j := by
      intro j hj hmem
      exact Nat.not_lt_of_ge (Nat.find_min' (show ∃ k, z ∈ U k from ⟨n, hn⟩) hmem) hj
    refine mem_iUnion.2 ⟨m, hz, hm, ?_⟩
    intro hmem
    rcases mem_iUnion.1 hmem with ⟨j, hj⟩
    rcases mem_iUnion.1 hj with ⟨hjm, hju⟩
    exact hnone j hjm hju
  have heq : (⋃ n, B n) = S := by
    apply subset_antisymm _ hsubset
    intro z hz
    rcases mem_iUnion.1 hz with ⟨n, hn⟩
    exact hn.1
  calc
    μ S = ∑' n, μ (B n) := by rw [← hsumμ, heq]
    _ ≤ ∑' n, (c * ν (B n)) := ENNReal.tsum_le_tsum hlocalB
    _ = c * ∑' n, ν (B n) := by rw [ENNReal.tsum_mul_left]
    _ = c * ν S := by rw [← hsumν, heq]

end
end VPSP.P2LocalMeasureComparison

#print axioms VPSP.P2LocalMeasureComparison.measure_le_smul_of_countable_measurable_cover
