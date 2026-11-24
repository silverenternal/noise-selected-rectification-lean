import Research.NoiseSelectedRectification.P2FiniteLeastIndexAllocationObstruction

/-!
# Allocation-rectangle zero-base obstruction

A compact zero-fibre core can be covered by a local physical rectangle while
the intersection of that rectangle with a later least-index allocation cell
has positive ambient volume and no zero-fibre point.  Thus compact-core
coverage alone cannot provide a usable own base for every allocated rectangle
piece.
-/

namespace VPSP.P2AllocatedRectangleZeroBaseObstruction

open MeasureTheory Set Topology
open VPSP.P2FiniteLeastIndexAllocationObstruction

noncomputable section

/-- A compact literal core contained in both overlapping chart sources. -/
def compactCore : Set (ℝ × ℝ) := Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ ({0} : Set ℝ)

/-- A closed local normal-times-tangent rectangle around that core. -/
def localRectangle : Set (ℝ × ℝ) :=
  Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-2) 2

/-- The actual later allocated portion of the local rectangle. -/
def allocatedRectanglePiece : Set (ℝ × ℝ) := D1 ∩ localRectangle

theorem isCompact_compactCore : IsCompact compactCore := by
  exact (isCompact_Icc.prod isCompact_singleton)

theorem compactCore_subset_localRectangle : compactCore ⊆ localRectangle := by
  intro z hz
  have hzsecond : z.2 = 0 := by simpa [compactCore] using hz.2
  change z ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-2) 2
  exact ⟨hz.1, ⟨by linarith, by linarith⟩⟩

theorem compactCore_subset_U0 : compactCore ⊆ U0 := by
  intro z hz
  refine ⟨?_, ?_⟩
  · change -2 < z.1 ∧ z.1 < 2
    exact ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  · change -1 < z.2 ∧ z.2 < 1
    have : z.2 = 0 := by simpa [compactCore] using hz.2
    rw [this]
    norm_num

theorem compactCore_subset_U1 : compactCore ⊆ U1 := by
  intro z hz
  refine ⟨?_, ?_⟩
  · change -1 < z.1 ∧ z.1 < 1
    exact ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  · change -3 < z.2 ∧ z.2 < 3
    have : z.2 = 0 := by simpa [compactCore] using hz.2
    rw [this]
    norm_num

/-- The entire closed local rectangle is contained in the second open source. -/
theorem localRectangle_subset_U1 : localRectangle ⊆ U1 := by
  intro z hz
  refine ⟨?_, ?_⟩
  · change -1 < z.1 ∧ z.1 < 1
    exact ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  · change -3 < z.2 ∧ z.2 < 3
    exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩

/-- Intersecting the later allocated cell with a local rectangle cannot
recover a zero base when the earlier source owns the whole zero slice. -/
theorem allocatedRectanglePiece_inter_zeroFibre_eq_empty :
    allocatedRectanglePiece ∩ zeroFibre = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro z hz
  have h : z ∈ D1 ∩ zeroFibre := ⟨hz.1.1, hz.2⟩
  rw [D1_inter_zeroFibre_eq_empty] at h
  exact h

theorem upper_rectangle_subset_allocatedRectanglePiece :
    Ioo (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ioo 1 2 ⊆ allocatedRectanglePiece := by
  intro z hz
  refine ⟨upper_rectangle_subset_D1 ?_, ?_⟩
  · exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
  · exact ⟨⟨le_of_lt hz.1.1, le_of_lt hz.1.2⟩,
      ⟨le_of_lt (by linarith [hz.2.1]), le_of_lt hz.2.2⟩⟩

/-- The base-free allocated rectangle piece still has positive ambient
volume, so deleting its empty zero slice cannot be an ambient null-set step. -/
theorem volume_allocatedRectanglePiece_pos : 0 < volume allocatedRectanglePiece := by
  have hupper : 0 < volume (Ioo (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ioo 1 2 : Set (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    simp only [Measure.prod_prod, Real.volume_Ioo]
    norm_num
  exact lt_of_lt_of_le hupper (measure_mono upper_rectangle_subset_allocatedRectanglePiece)

end
end VPSP.P2AllocatedRectangleZeroBaseObstruction

#print axioms VPSP.P2AllocatedRectangleZeroBaseObstruction.allocatedRectanglePiece_inter_zeroFibre_eq_empty
#print axioms VPSP.P2AllocatedRectangleZeroBaseObstruction.volume_allocatedRectanglePiece_pos
