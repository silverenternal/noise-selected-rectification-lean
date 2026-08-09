import Research.NoiseSelectedRectification.P2ProfileSharedAllocation

/-!
# Exact three-piece physical assembly for the profile posterior

This module contains no asymptotic inequality.  It records the exact measure
identity which makes the selected strict sheet, the countable root union, and
the physical complement one decomposition of the same ambient evidence.
-/

namespace VPSP.P2ProfileFullPhysicalAssembly

open Filter Topology MeasureTheory Set
open VPSP.P1UniformlySeparatedCleanFibreClass
open VPSP.P1UniformlySeparatedCleanFibreClass.UniformlySeparatedSimpleRootProfile
open VPSP.P2StrictProfileTubeGeometry
open VPSP.P2ProfileLiteralComplementGap
open VPSP.P2ProfileGaussianDensity
open VPSP.P2ProfileRootCountability

noncomputable section

/-- The root union written through the literal root subtype is exactly the
root part of `strictProfileTubeUnion`; this is an index change, not an
allocation choice. -/
theorem strictProfileTubeUnion_eq_sheet_union_rootUnion
    (profile : UniformlySeparatedSimpleRootProfile) (sigma : ℝ) :
    strictProfileTubeUnion profile sigma =
      strictProfileSheetTube ∪ ⋃ r : profile.roots, strictProfileRootTube (r : ℝ) sigma := by
  ext z
  simp [strictProfileTubeUnion]

/-- At an admissible radius, the strict selected strip is physically disjoint
from the entire countable root-tube union. -/
theorem strictProfileSheetTube_disjoint_rootUnion
    (profile : UniformlySeparatedSimpleRootProfile) {sigma : ℝ}
    (hsigma_quarter : sigma ≤ 1 / 4) :
    Disjoint strictProfileSheetTube
      (⋃ r : profile.roots, strictProfileRootTube (r : ℝ) sigma) := by
  refine Set.disjoint_iUnion_right.2 ?_
  intro r
  exact strictProfileSheetTube_disjoint_rootTube (r : ℝ) hsigma_quarter

/-- The actual density has an exact three-piece evidence identity on the
literal allocation.  The root index is the derived subtype, never an arbitrary
enumeration. -/
theorem fullProfileEvidence_eq_sheet_add_root_add_complement
    (profile : UniformlySeparatedSimpleRootProfile) {sigma epsilon : ℝ}
    (hsigma : sigma ≤ 1 / 4) :
    ∫ z : ℝ × ℝ, profileDensity profile epsilon z ∂volume =
      (∫ z in strictProfileSheetTube, profileDensity profile epsilon z ∂volume) +
      (∫ z in ⋃ r : profile.roots, strictProfileRootTube (r : ℝ) sigma,
        profileDensity profile epsilon z ∂volume) +
      ∫ z in (strictProfileTubeUnion profile sigma)ᶜ,
        profileDensity profile epsilon z ∂volume := by
  letI : Countable profile.roots := root_set_countable profile
  let rootUnion : Set (ℝ × ℝ) := ⋃ r : profile.roots, strictProfileRootTube (r : ℝ) sigma
  let allocation : Set (ℝ × ℝ) := strictProfileTubeUnion profile sigma
  have hroot_measurable : MeasurableSet rootUnion := by
    dsimp [rootUnion]
    exact MeasurableSet.iUnion fun r => measurableSet_strictProfileRootTube (r : ℝ) sigma
  have hdisjoint : Disjoint strictProfileSheetTube rootUnion := by
    dsimp [rootUnion]
    exact strictProfileSheetTube_disjoint_rootUnion profile hsigma
  have hallocation : allocation = strictProfileSheetTube ∪ rootUnion := by
    dsimp [allocation, rootUnion]
    exact strictProfileTubeUnion_eq_sheet_union_rootUnion profile sigma
  have halloc_measurable : MeasurableSet allocation := by
    rw [hallocation]
    exact measurableSet_strictProfileSheetTube.union hroot_measurable
  have hdensity_integrable := integrable_profileDensity profile epsilon
  have hsheet_root := MeasureTheory.setIntegral_union hdisjoint hroot_measurable
    hdensity_integrable.integrableOn hdensity_integrable.integrableOn
  have hallocation_complement :=
    MeasureTheory.integral_add_compl halloc_measurable hdensity_integrable
  calc
    ∫ z : ℝ × ℝ, profileDensity profile epsilon z ∂volume =
        (∫ z in allocation, profileDensity profile epsilon z ∂volume) +
          ∫ z in allocationᶜ, profileDensity profile epsilon z ∂volume :=
      hallocation_complement.symm
    _ = (∫ z in strictProfileSheetTube, profileDensity profile epsilon z ∂volume) +
        (∫ z in rootUnion, profileDensity profile epsilon z ∂volume) +
        ∫ z in allocationᶜ, profileDensity profile epsilon z ∂volume := by
      rw [hallocation, hsheet_root]
    _ = (∫ z in strictProfileSheetTube, profileDensity profile epsilon z ∂volume) +
        (∫ z in ⋃ r : profile.roots, strictProfileRootTube (r : ℝ) sigma,
          profileDensity profile epsilon z ∂volume) +
        ∫ z in (strictProfileTubeUnion profile sigma)ᶜ,
          profileDensity profile epsilon z ∂volume := by
      rfl

end

end VPSP.P2ProfileFullPhysicalAssembly

#print axioms VPSP.P2ProfileFullPhysicalAssembly.fullProfileEvidence_eq_sheet_add_root_add_complement
