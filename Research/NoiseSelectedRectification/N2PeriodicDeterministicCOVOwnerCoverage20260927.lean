import Research.NoiseSelectedRectification.N2PeriodicExplicitPlaneAtlasBridge20260927
import Research.NoiseSelectedRectification.N1PeriodicExplicitNonlinearSheetCOV20260927
import Research.NoiseSelectedRectification.N2PeriodicExplicitIsolatedCOV20260927
import Research.NoiseSelectedRectification.N2PeriodicCanonicalNonescapeProducer20260927

/-! The deterministic periodic replacement COV sources are matched to the
explicit physical owner cells. This proves uniform low-residual coverage from
the actual forward map, independently of the original least-grid chosen
sources and independently of canonical `hnonescape`. -/

namespace VPSP.N2PeriodicDeterministicCOVOwnerCoverage20260927

open Set
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.N2PeriodicExplicitPlaneAtlasBridge20260927
open VPSP.N1PeriodicExplicitNonlinearSheetCOV20260927
open VPSP.N2PeriodicExplicitIsolatedCOV20260927
open VPSP.N2PeriodicCanonicalNonescapeProducer20260927

/-- The replacement chart source assigned to each explicit physical owner.
This family is distinct from the original reciprocal-grid canonical source
balls and uses no `Classical.choose` strict-IFT neighborhoods. -/
def periodicReplacementCOVSourceByOwner : ℕ → Set Plane
  | 0 => planeToPair ⁻¹' nonlinearSheetSource
  | _ + 1 => planeToPair ⁻¹' isolatedCOVSource

/-- An isolated explicit physical box sits inside the matching replacement
upper-strip COV source, for every integer root. -/
theorem explicit_isolated_cell_subset_replacement_source (i : ℕ) :
    periodicExplicitPlaneCell 0 (i + 1) ⊆
      periodicReplacementCOVSourceByOwner (i + 1) := by
  intro x hx
  change planeToPair x ∈ isolatedCOVSource
  change planeToPair x ∈ periodicIsolatedTube (periodicIsolatedIndex i) at hx
  exact hx.2

/-- Any sufficiently low-residual point assigned to the explicit sheet
owner lies strictly within its deterministic nonlinear chart source. -/
theorem low_residual_sheet_owner_mem_replacement_source
    (x : Plane)
    (hx : ‖periodicNSRSSkeleton.residual x‖ < 1 / 8)
    (howner : x ∈ periodicExplicitPlaneCell 0 0) :
    x ∈ periodicReplacementCOVSourceByOwner 0 := by
  change planeToPair x ∈ nonlinearSheetSource
  change planeToPair x ∈ periodicSheetTube at howner
  rcases periodicNSRSSkeleton_small_residual_forces_vertical_bands x hx with
    hsheet | hisolated
  · exact hsheet.trans_le (by norm_num)
  · have hylo : (3 / 4 : ℝ) < (planeToPair x).2 := by
      linarith [(abs_lt.mp hisolated).1]
    have hyhi : (planeToPair x).2 ≤ (1 / 2 : ℝ) := howner.2.2
    linarith

/-- The actual periodic residual selects an explicit owner cell and its
matching deterministic COV source with one uniform threshold. This does not
identify or contain the original least-grid canonical source union. -/
theorem low_residual_has_matching_replacement_COV_owner
    (x : Plane)
    (hx : ‖periodicNSRSSkeleton.residual x‖ < 1 / 8) :
    ∃ i : ℕ, x ∈ periodicExplicitPlaneCell 0 i ∧
      x ∈ periodicReplacementCOVSourceByOwner i := by
  have hcell := periodicExplicitPlaneAllocation_uniform_nonescape x
    (lt_trans hx (by norm_num : (1 / 8 : ℝ) < 1 / 4))
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hcell
  refine ⟨i, hi, ?_⟩
  cases i with
  | zero => exact low_residual_sheet_owner_mem_replacement_source x hx hi
  | succ i => exact explicit_isolated_cell_subset_replacement_source i hi

/-- Every literal zero-fibre point has an owner whose deterministic
replacement chart is valid. The owner is from the explicit physical
allocation, not the original selected canonical allocation. -/
theorem zero_fibre_has_matching_replacement_COV_owner
    {x : Plane} (hx : x ∈ periodicNSRSSkeleton.zeroFibre) :
    ∃ i : ℕ, x ∈ periodicExplicitPlaneCell 0 i ∧
      x ∈ periodicReplacementCOVSourceByOwner i := by
  apply low_residual_has_matching_replacement_COV_owner x
  have hzero : periodicNSRSSkeleton.residual x = 0 := hx
  simp [hzero]

end VPSP.N2PeriodicDeterministicCOVOwnerCoverage20260927

#print axioms VPSP.N2PeriodicDeterministicCOVOwnerCoverage20260927.low_residual_has_matching_replacement_COV_owner
#print axioms VPSP.N2PeriodicDeterministicCOVOwnerCoverage20260927.zero_fibre_has_matching_replacement_COV_owner
