import Research.StratifiedChemicalTransport.Formal.Counterexamples

/-!
# Sharp finite branch-count theory

For a finite transport plan, the intrinsic branch count is the largest support
cardinality of a source fibre.  Incidence geometry gives a sharp upper bound,
and branch count at most one is equivalent to a Monge representation when every
source atom has positive mass.  The final symmetry example proves that the
unordered support and its edge weights are canonical, but a labelled "first
branch" is not intrinsic without extra structure.
-/

namespace Research.StratifiedChemicalTransport

variable {α β : Type*} [Fintype α] [Fintype β]

def positiveTargets
    {μ : MassProfile α} {ν : MassProfile β}
    (π : TransportPlan μ ν) (a : α) : Finset β :=
  Finset.univ.filter fun b => π.mass a b ≠ 0

def localBranchCount
    {μ : MassProfile α} {ν : MassProfile β}
    (π : TransportPlan μ ν) (a : α) : ℕ :=
  (positiveTargets π a).card

/-- Canonical conditional edge weight; the source mass is the normalizer. -/
noncomputable def canonicalWeight
    {μ : MassProfile α} {ν : MassProfile β}
    (π : TransportPlan μ ν) (a : α) (b : β) : ℚ :=
  (π.mass a b : ℚ) / (μ.mass a : ℚ)

theorem sum_canonicalWeight_eq_one
    {μ : MassProfile α} {ν : MassProfile β}
    (π : TransportPlan μ ν) (a : α) (source_pos : 0 < μ.mass a) :
    ∑ b, canonicalWeight π a b = 1 := by
  simp only [canonicalWeight, ← Finset.sum_div]
  rw [← Nat.cast_sum, π.source_marginal a]
  exact div_self (Nat.cast_ne_zero.mpr source_pos.ne')

theorem canonicalWeight_ne_zero_iff
    {μ : MassProfile α} {ν : MassProfile β}
    (π : TransportPlan μ ν) (a : α) (b : β) (source_pos : 0 < μ.mass a) :
    canonicalWeight π a b ≠ 0 ↔ b ∈ positiveTargets π a := by
  simp [canonicalWeight, positiveTargets, source_pos.ne']

/-- The least uniform graph-count bound, expressed as the maximum fibre support. -/
def minimalBranchNumber
    {μ : MassProfile α} {ν : MassProfile β}
    (π : TransportPlan μ ν) : ℕ :=
  Finset.univ.sup fun a => localBranchCount π a

def allowedTargets (allowed : α → β → Prop) [DecidableRel allowed]
    (a : α) : Finset β :=
  Finset.univ.filter fun b => allowed a b

/-- Maximum number of incidence-allowed exits at a source state. -/
def incidenceRank (allowed : α → β → Prop)
    [DecidableRel allowed] : ℕ :=
  Finset.univ.sup fun a => (allowedTargets allowed a).card

theorem localBranchCount_le_minimalBranchNumber
    {μ : MassProfile α} {ν : MassProfile β}
    (π : TransportPlan μ ν) (a : α) :
    localBranchCount π a ≤ minimalBranchNumber π := by
  exact Finset.le_sup (f := fun a => localBranchCount π a) (Finset.mem_univ a)

theorem minimalBranchNumber_le_iff
    {μ : MassProfile α} {ν : MassProfile β}
    (π : TransportPlan μ ν) (k : ℕ) :
    minimalBranchNumber π ≤ k ↔ ∀ a, localBranchCount π a ≤ k := by
  rw [minimalBranchNumber, Finset.sup_le_iff]
  simp

theorem positiveTargets_subset_allowed
    {μ : MassProfile α} {ν : MassProfile β}
    (π : TransportPlan μ ν)
    (allowed : α → β → Prop)
    [DecidableRel allowed]
    (supported : SupportedOn π allowed) (a : α) :
    positiveTargets π a ⊆ allowedTargets allowed a := by
  intro b hb
  simp only [positiveTargets, Finset.mem_filter, Finset.mem_univ, true_and] at hb
  simp only [allowedTargets, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra hnot
  exact hb (supported a b hnot)

theorem localBranchCount_le_incidenceCount
    {μ : MassProfile α} {ν : MassProfile β}
    (π : TransportPlan μ ν)
    (allowed : α → β → Prop)
    [DecidableRel allowed]
    (supported : SupportedOn π allowed) (a : α) :
    localBranchCount π a ≤ (allowedTargets allowed a).card := by
  exact Finset.card_le_card (positiveTargets_subset_allowed π allowed supported a)

theorem minimalBranchNumber_le_incidenceRank
    {μ : MassProfile α} {ν : MassProfile β}
    (π : TransportPlan μ ν)
    (allowed : α → β → Prop)
    [DecidableRel allowed]
    (supported : SupportedOn π allowed) :
    minimalBranchNumber π ≤ incidenceRank allowed := by
  rw [minimalBranchNumber_le_iff]
  intro a
  exact (localBranchCount_le_incidenceCount π allowed supported a).trans
    (Finset.le_sup (f := fun a => (allowedTargets allowed a).card) (Finset.mem_univ a))

theorem induced_plan_minimalBranchNumber_le_one [DecidableEq β]
    {μ : MassProfile α} {ν : MassProfile β}
    (π : TransportPlan μ ν) (f : α → β)
    (induced : InducedByMap π f) :
    minimalBranchNumber π ≤ 1 := by
  rw [minimalBranchNumber_le_iff]
  intro a
  rw [localBranchCount, Finset.card_le_one_iff]
  intro b b' hb hb'
  simp only [positiveTargets, Finset.mem_filter, Finset.mem_univ, true_and] at hb hb'
  have hb_map : b = f a := by
    by_contra hne
    have hmass := induced a b
    rw [inducedMass, if_neg (Ne.symm hne)] at hmass
    exact hb hmass
  have hb'_map : b' = f a := by
    by_contra hne
    have hmass := induced a b'
    rw [inducedMass, if_neg (Ne.symm hne)] at hmass
    exact hb' hmass
  exact hb_map.trans hb'_map.symm

theorem positiveTargets_nonempty_of_source_pos
    {μ : MassProfile α} {ν : MassProfile β}
    (π : TransportPlan μ ν)
    (source_pos : ∀ a, 0 < μ.mass a) (a : α) :
    (positiveTargets π a).Nonempty := by
  have hsum : 0 < ∑ b, π.mass a b := by
    rw [π.source_marginal a]
    exact source_pos a
  obtain ⟨b, _, hb⟩ := Finset.sum_pos_iff.mp hsum
  exact ⟨b, by simp [positiveTargets, hb.ne']⟩

theorem minimalBranchNumber_le_one_implies_monge [DecidableEq β]
    {μ : MassProfile α} {ν : MassProfile β}
    (π : TransportPlan μ ν)
    (source_pos : ∀ a, 0 < μ.mass a)
    (branch_one : minimalBranchNumber π ≤ 1) :
    ∃ f : α → β, InducedByMap π f := by
  classical
  have hnonempty : ∀ a, (positiveTargets π a).Nonempty :=
    positiveTargets_nonempty_of_source_pos π source_pos
  choose f hf using fun a => (hnonempty a).exists_mem
  have hlocal : ∀ a, localBranchCount π a ≤ 1 :=
    (minimalBranchNumber_le_iff π 1).mp branch_one
  have hunique : ∀ a b, b ∈ positiveTargets π a ↔ b = f a := by
    intro a b
    constructor
    · intro hb
      exact Finset.card_le_one_iff.mp (hlocal a) hb (hf a)
    · rintro rfl
      exact hf a
  have hsupported : SupportedOn π (fun a b => b ∈ positiveTargets π a) := by
    intro a b hb
    simp only [positiveTargets, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact Classical.byContradiction fun hmass => hb hmass
  exact ⟨f, unique_link_forces_monge π f
    (fun a b => b ∈ positiveTargets π a) hunique hsupported⟩

theorem minimalBranchNumber_le_one_iff_monge [DecidableEq β]
    {μ : MassProfile α} {ν : MassProfile β}
    (π : TransportPlan μ ν)
    (source_pos : ∀ a, 0 < μ.mass a) :
    minimalBranchNumber π ≤ 1 ↔ ∃ f : α → β, InducedByMap π f := by
  constructor
  · exact minimalBranchNumber_le_one_implies_monge π source_pos
  · rintro ⟨f, hf⟩
    exact induced_plan_minimalBranchNumber_le_one π f hf

/-- A colouring of every positive support edge by one of `k` graph labels,
with at most one target of each colour above a fixed source. -/
structure KGraphColoring
    {μ : MassProfile α} {ν : MassProfile β}
    (π : TransportPlan μ ν) (k : ℕ) where
  color : (a : α) → ↥(positiveTargets π a) → Fin k
  injective : (a : α) → Function.Injective (color a)

theorem KGraphColoring.minimalBranchNumber_le
    {μ : MassProfile α} {ν : MassProfile β}
    {π : TransportPlan μ ν} {k : ℕ}
    (coloring : KGraphColoring π k) :
    minimalBranchNumber π ≤ k := by
  rw [minimalBranchNumber_le_iff]
  intro a
  have hcard := Fintype.card_le_of_injective (coloring.color a) (coloring.injective a)
  simpa [localBranchCount] using hcard

noncomputable def graphColoringOfMinimalBranchBound
    {μ : MassProfile α} {ν : MassProfile β}
    (π : TransportPlan μ ν) (k : ℕ)
    (bound : minimalBranchNumber π ≤ k) : KGraphColoring π k := by
  have hlocal : ∀ a, localBranchCount π a ≤ k :=
    (minimalBranchNumber_le_iff π k).mp bound
  have hembedding : ∀ a, Nonempty (↥(positiveTargets π a) ↪ Fin k) := by
    intro a
    apply Function.Embedding.nonempty_of_card_le
    simpa [localBranchCount] using hlocal a
  exact {
    color := fun a => (Classical.choice (hembedding a)).toFun
    injective := fun a => (Classical.choice (hembedding a)).injective
  }

theorem minimalBranchNumber_le_iff_kGraphColoring
    {μ : MassProfile α} {ν : MassProfile β}
    (π : TransportPlan μ ν) (k : ℕ) :
    minimalBranchNumber π ≤ k ↔ Nonempty (KGraphColoring π k) := by
  constructor
  · intro bound
    exact ⟨graphColoringOfMinimalBranchBound π k bound⟩
  · rintro ⟨coloring⟩
    exact coloring.minimalBranchNumber_le

/-! ## Sharpness and the obstruction to canonical graph labels -/

def allBinaryExitsAllowed (_ : Unit) (_ : BinaryExit) : Prop := True

instance : DecidableRel allBinaryExitsAllowed := fun _ _ => isTrue trivial

theorem balancedSplit_localBranchCount :
    localBranchCount balancedSplitPlan () = 2 := by
  decide

theorem balancedSplit_minimalBranchNumber :
    minimalBranchNumber balancedSplitPlan = 2 := by
  decide

theorem allBinaryExits_incidenceRank :
    incidenceRank allBinaryExitsAllowed = 2 := by
  decide

theorem incidence_bound_is_sharp_on_balancedSplit :
    minimalBranchNumber balancedSplitPlan =
      incidenceRank allBinaryExitsAllowed := by
  decide

def swapExit : BinaryExit → BinaryExit
  | .left => .right
  | .right => .left

theorem swapExit_has_no_fixed_point (b : BinaryExit) : swapExit b ≠ b := by
  cases b <;> decide

theorem balancedSplit_is_swap_invariant :
    ∀ a b, balancedSplitPlan.mass a (swapExit b) = balancedSplitPlan.mass a b := by
  intro a b
  cases a
  cases b <;> rfl

/-- A symmetric plan cannot intrinsically choose a labelled first exit. -/
theorem no_swap_equivariant_first_branch :
    ¬ ∃ first : BinaryExit, swapExit first = first := by
  rintro ⟨first, hfixed⟩
  exact swapExit_has_no_fixed_point first hfixed

end Research.StratifiedChemicalTransport
