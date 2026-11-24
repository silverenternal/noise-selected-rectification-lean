import Research.NoiseSelectedRectification.G1_2MeasurableAllocationOwnerIndex20260918

/-!
# Countable measurable gluing for physical-base sections

The current allocation API already provides a Borel first-hit index on a
countable disjoint ambient allocation.  This file isolates the next valid
G1-2 adapter: if each indexed physical piece comes with a measurable local
section into a common base space, then these local sections glue to one
measurable section on the allocated union.  The statement neither constructs
the local sections nor identifies an allocated cell with a slice image; those
remain the NSR-S geometric obligations.
-/

namespace VPSP.G1_2CountableMeasurableSectionGluing20260921

open Set MeasureTheory
open VPSP.G1_2MeasurableAllocationOwnerIndex20260918

noncomputable section
open Classical

variable {X T : Type*} [MeasurableSpace X]

/-- Choose the local physical-base section indexed by the measurable
first-hit allocation owner. -/
noncomputable def gluedSection (A : ℕ → Set X)
    (localSection : ℕ → allocationUnion A → T) : allocationUnion A → T :=
  fun x => localSection (allocationOwnerIndex A x) x

/-- A countable Borel disjoint allocation and measurable local sections give a
measurable section on its allocated union.  This is the measurable gluing
step required after local chart sections have actually been supplied. -/
theorem measurable_gluedSection
    [MeasurableSpace T]
    (A : ℕ → Set X) (hA : ∀ n, MeasurableSet (A n))
    (localSection : ℕ → allocationUnion A → T)
    (hsection : ∀ n, Measurable (localSection n)) :
    Measurable (gluedSection A localSection) := by
  intro s hs
  have hpre : (gluedSection A localSection) ⁻¹' s =
      ⋃ n, (allocationOwnerIndex A) ⁻¹' ({n} : Set ℕ) ∩ (localSection n) ⁻¹' s := by
    ext x
    constructor
    · intro hx
      let n := allocationOwnerIndex A x
      refine Set.mem_iUnion.2 ⟨n, ?_⟩
      constructor
      · simp [n]
      · simpa [gluedSection, n] using hx
    · intro hx
      rcases Set.mem_iUnion.1 hx with ⟨n, hn⟩
      have hidx : allocationOwnerIndex A x = n := by simpa using hn.1
      simpa [gluedSection, hidx] using hn.2
  rw [hpre]
  exact MeasurableSet.iUnion fun n =>
    (measurableSet_preimage_allocationOwnerIndex A hA n).inter ((hsection n) hs)

/-- Pointwise local graph membership is preserved by the measurable gluing.
This lets a chart-by-chart ambient-to-base section certificate be used as one
section certificate on the whole allocated union. -/
theorem gluedSection_satisfies_of_local
    (A : ℕ → Set X) (hdisj : Pairwise (Function.onFun Disjoint A))
    (localSection : ℕ → allocationUnion A → T)
    (R : allocationUnion A → T → Prop)
    (hlocal : ∀ n (x : allocationUnion A), (x : X) ∈ A n → R x (localSection n x))
    (x : allocationUnion A) :
    R x (gluedSection A localSection x) := by
  apply hlocal (allocationOwnerIndex A x) x
  exact (allocationOwnerIndex_eq_iff_mem A hdisj x (allocationOwnerIndex A x)).mp rfl

end
end VPSP.G1_2CountableMeasurableSectionGluing20260921

#print axioms VPSP.G1_2CountableMeasurableSectionGluing20260921.measurable_gluedSection
#print axioms VPSP.G1_2CountableMeasurableSectionGluing20260921.gluedSection_satisfies_of_local
