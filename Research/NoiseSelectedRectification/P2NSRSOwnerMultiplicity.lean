import Mathlib

namespace VPSP
open scoped BigOperators

/-! Conditional finite-fibre owner/child budget interface for G2-2. -/

theorem sum_ownerFiber_budget_le_mul
    {α ι : Type*} [DecidableEq ι]
    (children : Finset α) (owner : α → ι) (label : ι)
    (childBudget : α → ℝ) (ownerBudget : ι → ℝ) (m : ℕ)
    (hcard : (children.filter (fun a => owner a = label)).card ≤ m)
    (hchild : ∀ a ∈ children, 0 ≤ childBudget a ∧ childBudget a ≤ ownerBudget (owner a))
    (howner : 0 ≤ ownerBudget label) :
    (children.filter (fun a => owner a = label)).sum childBudget ≤
      (m : ℝ) * ownerBudget label := by
  calc
    (children.filter (fun a => owner a = label)).sum childBudget
        ≤ (children.filter (fun a => owner a = label)).sum (fun _a => ownerBudget label) := by
          apply Finset.sum_le_sum
          intro a ha
          have ha' := Finset.mem_filter.mp ha
          exact (hchild a ha'.1).2.trans_eq (congrArg ownerBudget ha'.2)
    _ = ((children.filter (fun a => owner a = label)).card : ℝ) * ownerBudget label := by
      simp
    _ ≤ (m : ℝ) * ownerBudget label := by
      gcongr

/-- Uniformly bounded owner multiplicity transfers a summable owner budget to
the full child family, with an explicit global bound. No geometry is assumed
to supply the multiplicity hypothesis. -/
theorem summable_childBudget_of_owner_multiplicity
    {α ι : Type*} [DecidableEq ι]
    (owner : α → ι) (childBudget : α → ℝ) (ownerBudget : ι → ℝ) (m : ℕ)
    (hcard : ∀ (children : Finset α) (label : ι),
      (children.filter (fun a => owner a = label)).card ≤ m)
    (hchild : ∀ a, 0 ≤ childBudget a ∧ childBudget a ≤ ownerBudget (owner a))
    (howner : ∀ i, 0 ≤ ownerBudget i) (hsum : Summable ownerBudget) :
    Summable childBudget ∧ (∑' a, childBudget a) ≤ (m : ℝ) * ∑' i, ownerBudget i := by
  classical
  have hfinite (s : Finset α) : s.sum childBudget ≤ (m : ℝ) * ∑' i, ownerBudget i := by
    calc
      s.sum childBudget = (s.image owner).sum
          (fun i => (s.filter (fun a => owner a = i)).sum childBudget) := by
        symm
        exact Finset.sum_fiberwise_of_maps_to
          (fun a ha => Finset.mem_image_of_mem owner ha) childBudget
      _ ≤ (s.image owner).sum (fun i => (m : ℝ) * ownerBudget i) := by
        apply Finset.sum_le_sum
        intro i hi
        exact sum_ownerFiber_budget_le_mul s owner i childBudget ownerBudget m
          (hcard s i) (fun a _ => hchild a) (howner i)
      _ = (m : ℝ) * (s.image owner).sum ownerBudget := by rw [Finset.mul_sum]
      _ ≤ (m : ℝ) * ∑' i, ownerBudget i := by
        exact mul_le_mul_of_nonneg_left
          (hsum.sum_le_tsum (s.image owner) (fun i _ => howner i)) (Nat.cast_nonneg _)
  exact ⟨summable_of_sum_le (fun a => (hchild a).1) hfinite,
    Real.tsum_le_of_sum_le (fun a => (hchild a).1) hfinite⟩

/-- A stratum label alone cannot provide uniform finite multiplicity for all
natural-number indices even in the one-stratum case. -/
theorem no_uniform_owner_multiplicity_unit (owner : ℕ → Unit) :
    ¬ ∃ m : ℕ, ∀ children : Finset ℕ,
      (children.filter (fun a => owner a = ())).card ≤ m := by
  rintro ⟨m, hm⟩
  have h := hm (Finset.range (m + 1))
  have heq (a : ℕ) : owner a = () := Subsingleton.elim _ _
  simp only [heq, Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_range] at h
  omega

end VPSP

#print axioms VPSP.sum_ownerFiber_budget_le_mul
#print axioms VPSP.summable_childBudget_of_owner_multiplicity
#print axioms VPSP.no_uniform_owner_multiplicity_unit
