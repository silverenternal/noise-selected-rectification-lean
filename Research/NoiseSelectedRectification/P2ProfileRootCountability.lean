import Research.NoiseSelectedRectification.P2StrictProfileTubeGeometry

/-!
# Countability from literal separated physical root tubes

This is the first noncompact assembly lemma for the profile calibration. It
does not add an enumeration, a summability field, or a posterior conclusion to
the profile structure. Instead it derives countability of the literal root
set from two F-side consequences already proved in the strict tube module:
one common positive radius and pairwise disjoint, nonempty open root tubes in
the separable ambient plane.

The next P2-G2 step is quantitative: derive a Gaussian weighted packing bound
from the separation. Countability alone is deliberately not presented as that
stronger result.
-/

namespace VPSP.P2ProfileRootCountability

open Set
open VPSP.P1UniformlySeparatedCleanFibreClass
open VPSP.P1UniformlySeparatedCleanFibreClass.UniformlySeparatedSimpleRootProfile
open VPSP.P2StrictProfileTubeGeometry

noncomputable section

/-- Literal root tubes are open. Together with their nonempty physical
centres, this lets separability of `R x R` derive root countability without an
extra atlas-index assumption. -/
theorem isOpen_strictProfileRootTube (r rho : ℝ) :
    IsOpen (strictProfileRootTube r rho) := by
  unfold strictProfileRootTube
  exact (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
    (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const)

/-- A positive-radius literal root tube contains its physical centre. -/
theorem strictProfileRootTube_nonempty {r rho : ℝ} (hrho : 0 < rho) :
    (strictProfileRootTube r rho).Nonempty := by
  refine ⟨(r, 1), ?_⟩
  constructor <;> simpa using hrho

/-- Uniformly separated roots form a countable set, derived through their
literal pairwise-disjoint physical tubes. The proof uses no selected
enumeration and no posterior measure. -/
theorem root_set_countable (profile : UniformlySeparatedSimpleRootProfile) :
    profile.roots.Countable := by
  rcases exists_strictProfileTube_radius profile with
    ⟨rho, hrho, _hrho_quarter, _hsheet, hroot⟩
  have hdisjoint : Pairwise fun r s : profile.roots =>
      Disjoint (strictProfileRootTube (r : ℝ) rho) (strictProfileRootTube (s : ℝ) rho) := by
    intro r s hrs
    have hcoe_ne : (r : ℝ) ≠ (s : ℝ) := fun h => hrs (Subtype.ext h)
    exact hroot r.property s.property hcoe_ne
  have hcountable : Countable profile.roots :=
    hdisjoint.countable_of_isOpen_disjoint
      (fun r => isOpen_strictProfileRootTube (r : ℝ) rho)
      (fun r => strictProfileRootTube_nonempty hrho)
  exact hcountable

end

end VPSP.P2ProfileRootCountability

#print axioms VPSP.P2ProfileRootCountability.root_set_countable
