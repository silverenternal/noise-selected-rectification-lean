import Research.NoiseSelectedRectification.P1UniformlySeparatedCleanFibreClass
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Strict physical tube geometry for the first P2 profile route

The first Phase-II theorem class does not repair overlapping normal charts by
an index convention.  For the uniformly separated profile family, this file
derives the required literal physical allocation geometry: the selected sheet
strip and the root tubes are measurable and pairwise disjoint at the one
radius supplied by the F-side profile data.

This is geometry only.  It proves neither a countable Gaussian tail nor a
posterior limit.
-/

namespace VPSP.P2StrictProfileTubeGeometry

open MeasureTheory Set
open VPSP.P1UniformlySeparatedCleanFibreClass
open VPSP.P1UniformlySeparatedCleanFibreClass.UniformlySeparatedSimpleRootProfile

noncomputable section

/-- The selected codimension-one physical sheet window. -/
def strictProfileSheetTube : Set (ℝ × ℝ) := {z | |z.2| < (1 / 2 : ℝ)}

/-- The literal codimension-two physical window at one root. -/
def strictProfileRootTube (r rho : ℝ) : Set (ℝ × ℝ) :=
  {z | |z.1 - r| < rho ∧ |z.2 - 1| < rho}

theorem measurableSet_strictProfileSheetTube :
    MeasurableSet strictProfileSheetTube := by
  exact (isOpen_lt continuous_snd.abs continuous_const).measurableSet

theorem measurableSet_strictProfileRootTube (r rho : ℝ) :
    MeasurableSet (strictProfileRootTube r rho) := by
  unfold strictProfileRootTube
  exact (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).measurableSet.inter
    (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const).measurableSet

/-- The root windows are physically separated from the selected sheet by the
literal vertical gap, at every profile-admissible radius. -/
theorem strictProfileSheetTube_disjoint_rootTube
    (r : ℝ)
    {rho : ℝ} (hrho : rho ≤ 1 / 4) :
    Disjoint strictProfileSheetTube (strictProfileRootTube r rho) := by
  refine Set.disjoint_left.2 ?_
  intro z hzsheet hzroot
  have hy_upper : z.2 < 1 / 2 := lt_of_le_of_lt (le_abs_self _) hzsheet
  have hy_lower : 1 - rho < z.2 := by
    have h : -rho < z.2 - 1 := (abs_lt.mp hzroot.2).1
    linarith
  linarith

/-- Distinct root windows are physically disjoint whenever their centres use
the separation and common radius derived from the profile itself. -/
theorem strictProfileRootTube_disjoint_of_center_separation
    {r s rho separation : ℝ} (hseparation : 0 < separation)
    (hrootsep : separation ≤ |r - s|)
    (hrho : rho < separation / 4) :
    Disjoint (strictProfileRootTube r rho) (strictProfileRootTube s rho) := by
  have hstrict : 2 * rho < separation := by
    nlinarith
  refine Set.disjoint_left.2 ?_
  intro z hzleft hzright
  have hleft : |r - z.1| < rho := by simpa [abs_sub_comm] using hzleft.1
  have hright : |z.1 - s| < rho := hzright.1
  have htriangle : |r - s| ≤ |r - z.1| + |z.1 - s| := by
    calc
      |r - s| = |(r - z.1) + (z.1 - s)| := by
        congr 1
        ring
      _ ≤ |r - z.1| + |z.1 - s| := abs_add_le _ _
  have hsmall : |r - s| < 2 * rho := by linarith
  exact (not_lt_of_ge hrootsep) (hsmall.trans hstrict)

/-- The profile's own radius works directly: it produces a physically
disjoint tube family without a least-index overlap convention. -/
theorem exists_strictProfileTube_radius
    (profile : UniformlySeparatedSimpleRootProfile) :
    ∃ rho : ℝ, 0 < rho ∧ rho ≤ 1 / 4 ∧
      (∀ r, Disjoint strictProfileSheetTube (strictProfileRootTube r rho)) ∧
      (∀ ⦃r s : ℝ⦄, r ∈ profile.roots → s ∈ profile.roots → r ≠ s →
        Disjoint (strictProfileRootTube r rho) (strictProfileRootTube s rho)) := by
  rcases profile.exists_uniform_physical_geometry with
    ⟨separation, c, rho, eta, hsep, hc, hrho, hrho_sep, hrho_quarter,
      heta, hseparated, hcoercive, hgap⟩
  refine ⟨rho, hrho, hrho_quarter, ?_, ?_⟩
  · intro r
    exact strictProfileSheetTube_disjoint_rootTube r hrho_quarter
  · intro r s hrs hss hrs_ne
    exact strictProfileRootTube_disjoint_of_center_separation
      hsep (hseparated hrs hss hrs_ne) hrho_sep

end

end VPSP.P2StrictProfileTubeGeometry

#print axioms VPSP.P2StrictProfileTubeGeometry.strictProfileSheetTube_disjoint_rootTube
#print axioms VPSP.P2StrictProfileTubeGeometry.strictProfileRootTube_disjoint_of_center_separation
#print axioms VPSP.P2StrictProfileTubeGeometry.exists_strictProfileTube_radius
