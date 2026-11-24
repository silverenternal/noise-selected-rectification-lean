import Research.NoiseSelectedRectification.N2GenericTwoTermPhysicalAllocation20260927
import Research.NoiseSelectedRectification.N2ProfileClassSheetSecondOrder20260927
import Research.NoiseSelectedRectification.N2ProfileClassPhysicalCemetery20260927

/-! True profile-class full-evidence consumer. The root-union second-order
limit is deliberately explicit until its independent producer is checked. -/

namespace VPSP.N2ProfileClassFullEvidenceConsumer20260927

open Set Filter Topology MeasureTheory
open VPSP.P1PeriodicCleanFibreClass
open VPSP.P1PeriodicCleanFibreClass.PeriodicSimpleRootProfile
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.N2GenericTwoTermPhysicalAllocation20260927
open VPSP.N2ProfileClassSheetSecondOrder20260927
open VPSP.N2ProfileClassPhysicalCemetery20260927

noncomputable section

def profileClassFullEvidence (profile : PeriodicSimpleRootProfile)
    (epsilon : ℝ) : ℝ :=
  standardGaussianNormalizingConstant 2 *
    ∫ z : ℝ × ℝ, profileClassDensity profile epsilon z ∂volume

def profileClassPhysicalRootUnionMass (profile : PeriodicSimpleRootProfile)
    (rho epsilon : ℝ) : ℝ :=
  standardGaussianNormalizingConstant 2 *
    ∫ z in ⋃ r : profile.roots, ⋃ n : ℤ,
      profileClassRootBox profile rho r n,
      profileClassDensity profile epsilon z ∂volume

def profileClassPhysicalSheetMass (profile : PeriodicSimpleRootProfile)
    (epsilon : ℝ) : ℝ :=
  standardGaussianNormalizingConstant 2 *
    ∫ z in profileClassSheetStrip,
      profileClassDensity profile epsilon z ∂volume

def profileClassPhysicalCemeteryMass (profile : PeriodicSimpleRootProfile)
    (rho epsilon : ℝ) : ℝ :=
  standardGaussianNormalizingConstant 2 *
    ∫ z in (profileClassPhysicalRegion profile rho)ᶜ,
      profileClassDensity profile epsilon z ∂volume

theorem profileClassFullEvidence_eq_threePieces
    (profile : PeriodicSimpleRootProfile) {rho epsilon : ℝ}
    (hrho : rho ≤ 1 / 4) :
    profileClassFullEvidence profile epsilon =
      profileClassPhysicalSheetMass profile epsilon +
        profileClassPhysicalRootUnionMass profile rho epsilon +
          profileClassPhysicalCemeteryMass profile rho epsilon := by
  unfold profileClassFullEvidence profileClassPhysicalSheetMass
    profileClassPhysicalRootUnionMass profileClassPhysicalCemeteryMass
  rw [profileClass_fullDensity_eq_sheet_add_root_add_cemetery profile hrho]
  ring

theorem profileClassPhysicalSheetMass_secondOrder_remainder_tendsto_zero
    (profile : PeriodicSimpleRootProfile) :
    Tendsto (fun epsilon : ℝ =>
      (profileClassPhysicalSheetMass profile epsilon -
        profileSheetFirstCoefficient profile * epsilon) / epsilon ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := profilePhysicalOpenSheetMass_secondOrder_remainder_tendsto_zero profile
  have hden (epsilon : ℝ) (z : ℝ × ℝ) :
      profileClassDensity profile epsilon z =
        profilePhysicalDensity profile epsilon z := by
    unfold profileClassDensity profilePhysicalDensity
      VPSP.P2ProfileGaussianDensity.gaussianPrior
    congr 1
    ring
  have heq : (fun epsilon : ℝ =>
      (profileClassPhysicalSheetMass profile epsilon -
        profileSheetFirstCoefficient profile * epsilon) / epsilon ^ 2) =
      (fun epsilon : ℝ =>
        ((standardGaussianNormalizingConstant 2 *
          ∫ z in profileOpenSheetTube,
            profilePhysicalDensity profile epsilon z ∂volume) -
          epsilon * profileSheetFirstCoefficient profile) / epsilon ^ 2) := by
    funext epsilon
    simp only [profileClassPhysicalSheetMass, profileClassSheetStrip,
      profileOpenSheetTube, hden]
    ring
  rw [heq]
  exact h

theorem profileClassPhysicalCemeteryMass_secondOrder_tendsto_zero
    (profile : PeriodicSimpleRootProfile) {rho : ℝ}
    (hrho : 0 < rho) :
    Tendsto (fun epsilon : ℝ =>
      profileClassPhysicalCemeteryMass profile rho epsilon / epsilon ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨eta, hgap⟩ := exists_profileClassExteriorGap profile hrho
  have h := (profileClass_cemetery_mass_secondOrder_tendsto_zero profile hgap).const_mul
    (standardGaussianNormalizingConstant 2)
  have heq : (fun epsilon : ℝ =>
      profileClassPhysicalCemeteryMass profile rho epsilon / epsilon ^ 2) =
      (fun epsilon : ℝ => standardGaussianNormalizingConstant 2 *
        ((∫ z in (profileClassPhysicalRegion profile rho)ᶜ,
          profileClassDensity profile epsilon z ∂volume) / epsilon ^ 2)) := by
    funext epsilon
    unfold profileClassPhysicalCemeteryMass
    ring
  rw [heq]
  simpa using h

/-- Conditional downstream theorem, with the precise physical root-union
limit exposed as the sole pending producer interface. -/
theorem profileClassFullEvidence_secondOrder_of_rootUnionLimit
    (profile : PeriodicSimpleRootProfile) {rho A : ℝ}
    (hrho : 0 < rho) (hrhoUpper : rho ≤ 1 / 4)
    (hroot : Tendsto (fun epsilon : ℝ =>
      profileClassPhysicalRootUnionMass profile rho epsilon / epsilon ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 A)) :
    Tendsto (fun epsilon : ℝ =>
      (profileClassFullEvidence profile epsilon -
        profileSheetFirstCoefficient profile * epsilon -
          A * epsilon ^ 2) / epsilon ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hpartition : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      profileClassFullEvidence profile epsilon =
        profileClassPhysicalSheetMass profile epsilon +
          profileClassPhysicalRootUnionMass profile rho epsilon +
            profileClassPhysicalCemeteryMass profile rho epsilon :=
    Filter.Eventually.of_forall fun epsilon =>
      profileClassFullEvidence_eq_threePieces profile hrhoUpper
  have h := twoTerm_of_physical_partition 1
    (profileClassFullEvidence profile)
    (profileClassPhysicalSheetMass profile)
    (profileClassPhysicalRootUnionMass profile rho)
    (profileClassPhysicalCemeteryMass profile rho)
    (profileSheetFirstCoefficient profile) 0 A hpartition
    (by simpa using profileClassPhysicalSheetMass_secondOrder_remainder_tendsto_zero profile)
    (by simpa using hroot)
    (by simpa using profileClassPhysicalCemeteryMass_secondOrder_tendsto_zero profile hrho)
  simpa only [pow_one, one_add_one_eq_two, zero_add] using h

#print axioms VPSP.N2ProfileClassFullEvidenceConsumer20260927.profileClassFullEvidence_eq_threePieces
#print axioms VPSP.N2ProfileClassFullEvidenceConsumer20260927.profileClassFullEvidence_secondOrder_of_rootUnionLimit

end
end VPSP.N2ProfileClassFullEvidenceConsumer20260927
