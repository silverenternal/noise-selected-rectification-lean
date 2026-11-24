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

/-- A bounded continuous observable times the genuine density is integrable
on the whole ambient plane. This is the only analytic input needed to reuse
the literal physical partition for signed numerators. -/
theorem integrable_profileObservable
    (profile : UniformlySeparatedSimpleRootProfile) (epsilon : ℝ)
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ z, ‖test z‖ ≤ bound) :
    Integrable (fun z => test z * profileDensity profile epsilon z) volume := by
  refine ((integrable_profileDensity profile epsilon).const_mul bound).mono'
    (hcontinuous.mul (continuous_profileDensity profile epsilon)).aestronglyMeasurable ?_
  filter_upwards with z
  rw [norm_mul, Real.norm_of_nonneg (profileDensity_nonneg profile epsilon z)]
  exact mul_le_mul_of_nonneg_right (hbound z) (profileDensity_nonneg profile epsilon z)

/-- Absolute observable mass on any physical piece is bounded by its density
mass. This converts the already nonnegative root/complement estimates into
signed numerator estimates without inventing an observable-specific proxy. -/
theorem abs_setIntegral_profileObservable_le_bound_mul_density
    (profile : UniformlySeparatedSimpleRootProfile) (epsilon : ℝ)
    (test : ℝ × ℝ → ℝ) (bound : ℝ) (hbound : ∀ z, ‖test z‖ ≤ bound)
    (s : Set (ℝ × ℝ)) :
    |∫ z in s, test z * profileDensity profile epsilon z ∂volume| ≤
      bound * ∫ z in s, profileDensity profile epsilon z ∂volume := by
  have hmajorant : Integrable (fun z => bound * profileDensity profile epsilon z)
      (volume.restrict s) :=
    ((integrable_profileDensity profile epsilon).const_mul bound).integrableOn
  have hnorm := norm_integral_le_of_norm_le
    (f := fun z : ℝ × ℝ => test z * profileDensity profile epsilon z)
    (g := fun z : ℝ × ℝ => bound * profileDensity profile epsilon z)
    hmajorant
    (Filter.Eventually.of_forall fun z => by
      rw [norm_mul, Real.norm_of_nonneg (profileDensity_nonneg profile epsilon z)]
      exact mul_le_mul_of_nonneg_right (hbound z) (profileDensity_nonneg profile epsilon z))
  simpa only [Real.norm_eq_abs, MeasureTheory.integral_const_mul] using hnorm

/-- The exact three-piece identity is valid for every bounded continuous
observable numerator, not only for nonnegative evidence. -/
theorem fullProfileObservable_eq_sheet_add_root_add_complement
    (profile : UniformlySeparatedSimpleRootProfile) {sigma epsilon : ℝ}
    (hsigma : sigma ≤ 1 / 4) (test : ℝ × ℝ → ℝ)
    (hcontinuous : Continuous test) (bound : ℝ) (hbound : ∀ z, ‖test z‖ ≤ bound) :
    ∫ z : ℝ × ℝ, test z * profileDensity profile epsilon z ∂volume =
      (∫ z in strictProfileSheetTube, test z * profileDensity profile epsilon z ∂volume) +
      (∫ z in ⋃ r : profile.roots, strictProfileRootTube (r : ℝ) sigma,
        test z * profileDensity profile epsilon z ∂volume) +
      ∫ z in (strictProfileTubeUnion profile sigma)ᶜ,
        test z * profileDensity profile epsilon z ∂volume := by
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
  have hintegrable := integrable_profileObservable profile epsilon test hcontinuous bound hbound
  have hsheet_root := MeasureTheory.setIntegral_union hdisjoint hroot_measurable
    hintegrable.integrableOn hintegrable.integrableOn
  have hallocation_complement := MeasureTheory.integral_add_compl halloc_measurable hintegrable
  calc
    ∫ z : ℝ × ℝ, test z * profileDensity profile epsilon z ∂volume =
        (∫ z in allocation, test z * profileDensity profile epsilon z ∂volume) +
          ∫ z in allocationᶜ, test z * profileDensity profile epsilon z ∂volume :=
      hallocation_complement.symm
    _ = (∫ z in strictProfileSheetTube, test z * profileDensity profile epsilon z ∂volume) +
        (∫ z in rootUnion, test z * profileDensity profile epsilon z ∂volume) +
        ∫ z in allocationᶜ, test z * profileDensity profile epsilon z ∂volume := by
      rw [hallocation, hsheet_root]
    _ = (∫ z in strictProfileSheetTube, test z * profileDensity profile epsilon z ∂volume) +
        (∫ z in ⋃ r : profile.roots, strictProfileRootTube (r : ℝ) sigma,
          test z * profileDensity profile epsilon z ∂volume) +
        ∫ z in (strictProfileTubeUnion profile sigma)ᶜ,
          test z * profileDensity profile epsilon z ∂volume := by
      rfl

end

end VPSP.P2ProfileFullPhysicalAssembly

#print axioms VPSP.P2ProfileFullPhysicalAssembly.fullProfileEvidence_eq_sheet_add_root_add_complement
#print axioms VPSP.P2ProfileFullPhysicalAssembly.fullProfileObservable_eq_sheet_add_root_add_complement
#print axioms VPSP.P2ProfileFullPhysicalAssembly.abs_setIntegral_profileObservable_le_bound_mul_density
