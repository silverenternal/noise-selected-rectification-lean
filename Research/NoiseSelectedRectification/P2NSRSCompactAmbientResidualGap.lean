import Research.NoiseSelectedRectification.P2NSRSFiniteHeadResidualGapCriterion

/-!
# Compact ambient residual gap for a finite rectangle head

A compact ambient set whose zero-fibre points lie in the interior of a
rectangle union has a uniform positive residual gap on its complement of
that interior.  This is a conditional topological bridge only: it does not
construct such a compact ambient set for the current NSR-S source head.
-/

namespace VPSP.P2NSRSCompactAmbientResidualGap

open Set Topology
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSFiniteHeadResidualGapCriterion

noncomputable section

/-- A continuous residual has a positive uniform norm lower bound on the
part of a compact ambient set outside a rectangle union's interior, provided
that every zero-fibre point of that compact set lies in that interior. -/
theorem exists_pos_residual_lowerBound_on_compact_diff_interior
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (C R : Set (NSRSAmbient d))
    (hC : IsCompact C)
    (hzero : data.zeroFibre ∩ C ⊆ interior R)
    (hcontinuous : Continuous data.residual) :
    ∃ level : ℝ, 0 < level ∧ ∀ z ∈ C \ interior R, level ≤ ‖data.residual z‖ := by
  let D : Set (NSRSAmbient d) := C \ interior R
  have hD : IsCompact D := hC.diff isOpen_interior
  have hpositive : ∀ z ∈ D, (0 : ℝ) < ‖data.residual z‖ := by
    intro z hz
    rw [norm_pos_iff]
    intro hres
    have hzeroMem : z ∈ data.zeroFibre := by
      exact hres
    exact hz.2 (hzero ⟨hzeroMem, hz.1⟩)
  obtain ⟨level, hlevel, hlower⟩ :=
    hD.exists_forall_le' hcontinuous.norm.continuousOn hpositive
  exact ⟨level, hlevel, hlower⟩

/-- The compact ambient hypothesis gives the finite-head residual gap needed
by the existing open-near-level rectangle-exhaustion criterion. -/
theorem exists_pos_inter_residualNearLevelSet_subset_of_compact_ambient
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (H C R : Set (NSRSAmbient d))
    (hH : H ⊆ C)
    (hC : IsCompact C)
    (hzero : data.zeroFibre ∩ C ⊆ interior R)
    (hcontinuous : Continuous data.residual) :
    ∃ level : ℝ, 0 < level ∧ H ∩ residualNearLevelSet data level ⊆ R := by
  obtain ⟨level, hlevel, hlower⟩ :=
    exists_pos_residual_lowerBound_on_compact_diff_interior
      data C R hC hzero hcontinuous
  refine ⟨level, hlevel, ?_⟩
  apply (inter_residualNearLevelSet_subset_iff_omitted_residual_lowerBound data H R level).mpr
  intro z hz
  have hzC : z ∈ C := hH hz.1
  have hznotInterior : z ∉ interior R := by
    intro hzInterior
    exact hz.2 (interior_subset hzInterior)
  exact hlower z ⟨hzC, hznotInterior⟩

end
end VPSP.P2NSRSCompactAmbientResidualGap

#print axioms VPSP.P2NSRSCompactAmbientResidualGap.exists_pos_residual_lowerBound_on_compact_diff_interior
#print axioms VPSP.P2NSRSCompactAmbientResidualGap.exists_pos_inter_residualNearLevelSet_subset_of_compact_ambient
