import Mathlib

/-!
# Owner incidence does not imply fibre purity

The owner-incidence identity is a restriction identity.  It cannot by itself
upgrade an ambient allocated cell to a subset of the target fibre.  The
two-point model below records this exact logical gap without using any NSR-S
definitions.
-/

namespace VPSP.G1_2OwnerIncidenceFibrePurityCountermodel20260918

open Set

noncomputable section

def ambientPiece : Set ℝ := {0, 1}
def zeroFibre : Set ℝ := ({0} : Set ℝ)
def ownerStratum : Set ℝ := Set.univ

theorem ambientPiece_subset_ownerStratum : ambientPiece ⊆ ownerStratum := by
  intro z hz
  exact Set.mem_univ z

theorem ambientPiece_inter_zeroFibre_eq_zeroFibre :
    ambientPiece ∩ zeroFibre = zeroFibre := by
  ext z
  constructor
  · intro hz
    exact hz.2
  · intro hz
    refine ⟨?_, hz⟩
    rcases hz with rfl
    simp [ambientPiece]

theorem ambientPiece_not_subset_zeroFibre : ¬ ambientPiece ⊆ zeroFibre := by
  intro hsub
  have hmem : (1 : ℝ) ∈ ambientPiece := by
    simp [ambientPiece]
  have hzero := hsub hmem
  norm_num [zeroFibre] at hzero

theorem owner_incidence_restriction_does_not_imply_fibre_purity :
    ambientPiece ⊆ ownerStratum ∧
      ambientPiece ∩ zeroFibre = zeroFibre ∧
      ¬ ambientPiece ⊆ zeroFibre := by
  exact ⟨ambientPiece_subset_ownerStratum,
    ambientPiece_inter_zeroFibre_eq_zeroFibre,
    ambientPiece_not_subset_zeroFibre⟩

end
end VPSP.G1_2OwnerIncidenceFibrePurityCountermodel20260918

#print axioms VPSP.G1_2OwnerIncidenceFibrePurityCountermodel20260918.owner_incidence_restriction_does_not_imply_fibre_purity
