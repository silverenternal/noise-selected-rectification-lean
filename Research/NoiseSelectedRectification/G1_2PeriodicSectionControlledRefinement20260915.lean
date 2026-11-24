import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionPhysicalAllocation

/-!
# Periodic section-controlled owner refinement

The periodic mixed-codimension witness has a literal physical allocation with
different normal windows above the same horizontal coordinate.  Consequently
the useful refinement is an ambient partition described by normal *sections*,
not a partition of the tangent base assigning one normal window to each base
point.  This file makes that distinction formal.

The result is scoped to the explicit periodic witness.  It neither promotes a
general G1-2 common-tube theorem nor changes the existing physical allocation.
-/

namespace VPSP.G1_2PeriodicSectionControlledRefinement20260915

open Set
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation

noncomputable section

/-- The normal section of the already-owned physical cell over horizontal
coordinate `t`.  A point may have different owners at different normals over
the same `t`; this is exactly the information a base-only partition loses. -/
def periodicOwnerSection (i : ℕ) (t : ℝ) : Set ℝ :=
  {v | (t, v) ∈ periodicTubeCell 0 i}

/-- Reassemble an owned cell from its normal sections. -/
def periodicSectionControlledCell (i : ℕ) : Set (ℝ × ℝ) :=
  {z | z.2 ∈ periodicOwnerSection i z.1}

/-- The low-energy part of one section-controlled owner cell. -/
def periodicLowEnergySectionOwner (i : ℕ) : Set (ℝ × ℝ) :=
  {z | periodicMixedEnergy z ≤ (1 / 16 : ℝ) ∧ z ∈ periodicSectionControlledCell i}

/-- The internal remainder after all section-controlled owners are retained. -/
def periodicLowEnergySectionRemainder : Set (ℝ × ℝ) :=
  {z | periodicMixedEnergy z ≤ (1 / 16 : ℝ)} \ ⋃ i, periodicSectionControlledCell i

/-- Section reconstruction is exact for every cell of the existing periodic
physical allocation. -/
theorem periodicSectionControlledCell_eq_periodicTubeCell (i : ℕ) :
    periodicSectionControlledCell i = periodicTubeCell 0 i := by
  ext z
  rfl

/-- The sheet's section is the same closed normal interval above every base
point. -/
theorem periodicOwnerSection_zero (t : ℝ) :
    periodicOwnerSection 0 t = Icc (-(1 / 2 : ℝ)) (1 / 2) := by
  ext v
  simp [periodicOwnerSection, periodicTubeCell, periodicSheetTube]

/-- An isolated owner's section is active only in its own horizontal interval.
This permits distinct normal owners over one horizontal coordinate. -/
theorem periodicOwnerSection_succ (i : ℕ) (t : ℝ) :
    periodicOwnerSection (i + 1) t =
      if t ∈ Ioo (((periodicIsolatedIndex i : ℤ) : ℝ) - 1 / 4)
          (((periodicIsolatedIndex i : ℤ) : ℝ) + 1 / 4)
      then Ioo (1 / 2 : ℝ) (3 / 2)
      else ∅ := by
  ext v
  simp [periodicOwnerSection, periodicTubeCell, periodicIsolatedTube]

/-- The section-controlled cells retain the existing disjoint ownership. -/
theorem periodicSectionControlledCell_pairwise_disjoint :
    Pairwise (Function.onFun Disjoint periodicSectionControlledCell) := by
  intro i j hij
  change Disjoint (periodicSectionControlledCell i) (periodicSectionControlledCell j)
  rw [periodicSectionControlledCell_eq_periodicTubeCell i,
    periodicSectionControlledCell_eq_periodicTubeCell j]
  exact periodicTubeCell_pairwise_disjoint 0 hij

/-- The existing physical allocation is exactly the union of its
section-controlled reassembly. -/
theorem iUnion_periodicSectionControlledCell_eq_allocated :
    (⋃ i, periodicSectionControlledCell i) = ⋃ i, periodicTubeCell 0 i := by
  simp_rw [periodicSectionControlledCell_eq_periodicTubeCell]

/-- Every low-energy point has an owner in the section-controlled partition. -/
theorem lowEnergy_subset_iUnion_periodicSectionControlledCell :
    {z : ℝ × ℝ | periodicMixedEnergy z ≤ (1 / 16 : ℝ)} ⊆
      ⋃ i, periodicSectionControlledCell i := by
  intro z hz
  rw [iUnion_periodicSectionControlledCell_eq_allocated]
  exact lowEnergy_mem_periodicAllocatedTubeUnion z hz

/-- A low-energy point has exactly one physical owner.  Uniqueness is at the
ambient point level, which is compatible with several normal sections over a
single tangent coordinate. -/
theorem existsUnique_periodicSectionOwner_of_lowEnergy {z : ℝ × ℝ}
    (hz : periodicMixedEnergy z ≤ (1 / 16 : ℝ)) :
    ∃! i, z ∈ periodicSectionControlledCell i := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp
    (lowEnergy_subset_iUnion_periodicSectionControlledCell hz)
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hji
  have hij : i ≠ j := fun h => hji h.symm
  exact Set.disjoint_left.mp
    (periodicSectionControlledCell_pairwise_disjoint hij) hi hj

/-- The low-energy owner pieces are pairwise disjoint. -/
theorem periodicLowEnergySectionOwner_pairwise_disjoint :
    Pairwise (Function.onFun Disjoint periodicLowEnergySectionOwner) := by
  intro i j hij
  apply Set.disjoint_left.2
  intro z hzi hzj
  exact Set.disjoint_left.mp
    (periodicSectionControlledCell_pairwise_disjoint hij) hzi.2 hzj.2

/-- Exact reassembly of the low-energy region by section-controlled owners. -/
theorem iUnion_periodicLowEnergySectionOwner_eq_lowEnergy :
    (⋃ i, periodicLowEnergySectionOwner i) =
      {z : ℝ × ℝ | periodicMixedEnergy z ≤ (1 / 16 : ℝ)} := by
  ext z
  constructor
  · intro hz
    rcases Set.mem_iUnion.mp hz with ⟨i, hi⟩
    exact hi.1
  · intro hz
    obtain ⟨i, hi, _⟩ := existsUnique_periodicSectionOwner_of_lowEnergy hz
    exact Set.mem_iUnion.mpr ⟨i, hz, hi⟩

/-- There is no unallocated internal remainder inside the periodic low-energy
region.  This is the required internal remainder control for this model. -/
theorem periodicLowEnergySectionRemainder_eq_empty :
    periodicLowEnergySectionRemainder = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro z hz
  exact hz.2 (lowEnergy_subset_iUnion_periodicSectionControlledCell hz.1)

/-- Outside the section-controlled owner union, the actual periodic residual
has the same fixed `1/16` energy barrier as the original physical cemetery. -/
theorem one_sixteenth_le_periodicEnergy_outside_sectionControlledOwners
    {z : ℝ × ℝ} (hz : z ∉ ⋃ i, periodicSectionControlledCell i) :
    (1 / 16 : ℝ) ≤ periodicMixedEnergy z := by
  apply one_sixteenth_le_periodicEnergy_on_periodicTubeCemetery
    (epsilon := 0)
  rw [periodicTubeCemetery, ← iUnion_periodicSectionControlledCell_eq_allocated]
  exact hz

end
end VPSP.G1_2PeriodicSectionControlledRefinement20260915

#print axioms VPSP.G1_2PeriodicSectionControlledRefinement20260915.periodicOwnerSection_succ
#print axioms VPSP.G1_2PeriodicSectionControlledRefinement20260915.existsUnique_periodicSectionOwner_of_lowEnergy
#print axioms VPSP.G1_2PeriodicSectionControlledRefinement20260915.iUnion_periodicLowEnergySectionOwner_eq_lowEnergy
#print axioms VPSP.G1_2PeriodicSectionControlledRefinement20260915.periodicLowEnergySectionRemainder_eq_empty
#print axioms VPSP.G1_2PeriodicSectionControlledRefinement20260915.one_sixteenth_le_periodicEnergy_outside_sectionControlledOwners
