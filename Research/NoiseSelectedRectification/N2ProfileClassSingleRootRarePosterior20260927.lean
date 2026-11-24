import Research.NoiseSelectedRectification.N2ProfileClassRarePosteriorRate20260927

/-! Each fixed physical root box has its own rare posterior coefficient,
using the same common radius as the countable root-union producer. -/

namespace VPSP.N2ProfileClassSingleRootRarePosterior20260927

open Filter Topology MeasureTheory Set
open VPSP.P1PeriodicCleanFibreClass
open VPSP.N2ProfileClassIsolatedAtoms20260927
open VPSP.N2ProfileClassIsolatedPhysicalCOV20260927
open VPSP.N2ProfileClassIsolatedSeries20260927
open VPSP.N2ProfileRootBoxCountableReassembly20260927
open VPSP.N2ProfileClassPhysicalCemetery20260927
open VPSP.N2ProfileClassFullEvidenceConsumer20260927
open VPSP.N2ProfileClassFullEvidenceFromGeometry20260927
open VPSP.N2ProfileClassTwoTermPositivity20260927
open VPSP.N2ProfileClassRarePosteriorRate20260927
open VPSP.N2ProfileClassSheetSecondOrder20260927
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.N2GenericRarePosteriorPhysicalAllocation20260927

noncomputable section

def profileClassPhysicalRootBoxMass (profile : PeriodicSimpleRootProfile)
    (ρ ε : ℝ) (i : RootLabel profile) : ℝ :=
  ∫ z in profileClassRootBox profile ρ i.1 i.2,
    VPSP.N2ProfileClassIsolatedPhysicalCOV20260927.profilePhysicalDensity profile ε z ∂volume

/-- Literal Gaussian-prior Bayes probability of one fixed physical box. -/
def profileClassPosteriorRootBoxProbability (profile : PeriodicSimpleRootProfile)
    (ρ ε : ℝ) (i : RootLabel profile) : ℝ :=
  (∫ z in profileClassRootBox profile ρ i.1 i.2,
      profileClassDensity profile ε z ∂volume) /
    (∫ z : ℝ × ℝ, profileClassDensity profile ε z ∂volume)

theorem profileClassPosteriorRootBoxProbability_bayes
    (profile : PeriodicSimpleRootProfile) (ρ ε : ℝ) (i : RootLabel profile)
    (hE : profileClassFullEvidence profile ε ≠ 0) :
    profileClassPosteriorRootBoxProbability profile ρ ε i =
      profileClassPhysicalRootBoxMass profile ρ ε i /
        profileClassFullEvidence profile ε := by
  have hC : standardGaussianNormalizingConstant 2 ≠ 0 :=
    ne_of_gt (standardGaussianNormalizingConstant_pos 2)
  have hden : (∫ z : ℝ × ℝ, profileClassDensity profile ε z ∂volume) ≠ 0 := by
    intro hz
    apply hE
    simp [profileClassFullEvidence, hz]
  have hnum : profileClassPhysicalRootBoxMass profile ρ ε i =
      standardGaussianNormalizingConstant 2 *
        ∫ z in profileClassRootBox profile ρ i.1 i.2,
          profileClassDensity profile ε z ∂volume := by
    unfold profileClassPhysicalRootBoxMass
    rw [← integral_const_mul]
    apply setIntegral_congr_fun (measurableSet_profileClassRootBox profile ρ i.1 i.2)
    intro z _
    exact normalized_density_eq_classDensity profile ε z
  unfold profileClassPosteriorRootBoxProbability profileClassFullEvidence
  rw [hnum]
  field_simp [hC, hden]

theorem profileClassPhysicalRootBoxMass_secondOrder_tendsto
    (profile : PeriodicSimpleRootProfile)
    {ρ δ c : ℝ} (hρ : 0 < ρ) (hρδ : ρ < δ)
    (hρhalf : ρ ≤ 1 / 2) (hc : 0 < c)
    (hcoercive : ∀ r ∈ profile.roots, ∀ n : ℤ, ∀ u : ℝ,
      |u| < δ → c * |u| ≤ |profile.g (profile.periodicRootPoint r n + u)|)
    (i : RootLabel profile) :
    Tendsto (fun ε : ℝ => profileClassPhysicalRootBoxMass profile ρ ε i / ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (isolatedCellCoefficient profile i)) := by
  have hcell := isolatedScaledCellMass_tendsto profile hρ hρδ hρhalf hc hcoercive i
  have hfun : (fun ε : ℝ => profileClassPhysicalRootBoxMass profile ρ ε i / ε ^ 2)
      =ᶠ[𝓝[>] (0 : ℝ)] (fun ε => isolatedScaledCellMass profile ρ ε i) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    change (∫ z in physicalRootBox (profile.periodicRootPoint i.1.1 i.2) ρ,
      VPSP.N2ProfileClassIsolatedPhysicalCOV20260927.profilePhysicalDensity profile ε z ∂volume) /
      ε ^ 2 = isolatedScaledCellMass profile ρ ε i
    rw [physicalRootBox_mass_eq_scaled profile
      (profile.periodicRootPoint_is_root i.1.2 i.2) hε]
    simp only [isolatedScaledCellMass]
    field_simp [ne_of_gt hε]
  exact hcell.congr' hfun.symm

theorem profileClassFullEvidence_firstOrder_tendsto
    (profile : PeriodicSimpleRootProfile) :
    Tendsto (fun ε : ℝ => profileClassFullEvidence profile ε / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (profileSheetFirstCoefficient profile)) := by
  have hfull := (profileClassFullEvidence_unconditional_twoTerm profile).2
  have h := leadingEvidence_of_twoTerm 1
    (profileClassFullEvidence profile) (profileSheetFirstCoefficient profile)
    (∑' i : RootLabel profile, isolatedCellCoefficient profile i)
    (by simpa only [pow_one, one_add_one_eq_two] using hfull)
  simpa only [pow_one] using h

/-- The actual single-box Bayes probability has the root-specific rare rate
under the same geometric radius certificate used by the union producer. -/
theorem profileClassPosteriorRootBox_div_epsilon_tendsto
    (profile : PeriodicSimpleRootProfile)
    {ρ δ c : ℝ} (hρ : 0 < ρ) (hρδ : ρ < δ)
    (hρhalf : ρ ≤ 1 / 2) (hc : 0 < c)
    (hcoercive : ∀ r ∈ profile.roots, ∀ n : ℤ, ∀ u : ℝ,
      |u| < δ → c * |u| ≤ |profile.g (profile.periodicRootPoint r n + u)|)
    (i : RootLabel profile) :
    Tendsto (fun ε : ℝ => profileClassPosteriorRootBoxProbability profile ρ ε i / ε)
      (𝓝[>] (0 : ℝ))
      (𝓝 (isolatedCellCoefficient profile i /
        profileSheetFirstCoefficient profile)) := by
  have hnum := profileClassPhysicalRootBoxMass_secondOrder_tendsto
    profile hρ hρδ hρhalf hc hcoercive i
  have hden := profileClassFullEvidence_firstOrder_tendsto profile
  have hratio := hnum.div hden (ne_of_gt (profileSheetFirstCoefficient_pos profile))
  have hEpos := profileClassFullEvidence_eventually_pos profile
  have hidentity : (fun ε : ℝ => profileClassPosteriorRootBoxProbability profile ρ ε i / ε)
      =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => (profileClassPhysicalRootBoxMass profile ρ ε i / ε ^ 2) /
        (profileClassFullEvidence profile ε / ε)) := by
    filter_upwards [hEpos, self_mem_nhdsWithin] with ε hE hε
    change 0 < ε at hε
    rw [profileClassPosteriorRootBoxProbability_bayes profile ρ ε i (ne_of_gt hE)]
    field_simp [ne_of_gt hε, ne_of_gt hE]
  exact hratio.congr' hidentity.symm

/-- The common geometry certificate yields one and the same radius for the
countable root-union rate and every fixed root-box rate. -/
theorem exists_common_radius_rootUnion_and_eachRoot_rareRate
    (profile : PeriodicSimpleRootProfile) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 4 ∧
      Tendsto (fun ε : ℝ =>
        profileClassPosteriorRootUnionProbability profile ρ ε / ε)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((∑' i : RootLabel profile, isolatedCellCoefficient profile i) /
          profileSheetFirstCoefficient profile)) ∧
      ∀ i : RootLabel profile,
        Tendsto (fun ε : ℝ =>
          profileClassPosteriorRootBoxProbability profile ρ ε i / ε)
          (𝓝[>] (0 : ℝ))
          (𝓝 (isolatedCellCoefficient profile i /
            profileSheetFirstCoefficient profile)) := by
  obtain ⟨ρ, σ, δ, c, hρ, _hσ, _hδ, hc, _hρthird, hρδ,
    hρquarter, hρsep, hsep, hcoercive⟩ := exists_common_root_box_radius profile
  have hρhalf : ρ ≤ 1 / 2 := by linarith
  refine ⟨ρ, hρ, hρquarter, ?_, ?_⟩
  · have hseries := isolatedScaledCellMass_tsum_tendsto
      profile hρ hρδ hρhalf hc hcoercive
    have hroot : Tendsto (fun ε : ℝ =>
        profileClassPhysicalRootUnionMass profile ρ ε / ε ^ 2)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑' i : RootLabel profile, isolatedCellCoefficient profile i)) := by
      have hfun : (fun ε : ℝ =>
          profileClassPhysicalRootUnionMass profile ρ ε / ε ^ 2)
          =ᶠ[𝓝[>] (0 : ℝ)]
          (fun ε : ℝ => ∑' i : RootLabel profile,
            isolatedScaledCellMass profile ρ ε i) := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        change 0 < ε at hε
        rw [profileClassPhysicalRootUnionMass_eq_producer]
        rw [physicalRootUnion_mass_eq_scaledSeries profile hε hρ hρδ hρhalf hc
          hρsep hsep hcoercive]
        field_simp [ne_of_gt hε]
      exact hseries.congr' hfun.symm
    have hden := profileClassFullEvidence_firstOrder_tendsto profile
    have hratio := hroot.div hden
      (ne_of_gt (profileSheetFirstCoefficient_pos profile))
    have hEpos := profileClassFullEvidence_eventually_pos profile
    have hidentity : (fun ε : ℝ =>
        profileClassPosteriorRootUnionProbability profile ρ ε / ε)
        =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε => (profileClassPhysicalRootUnionMass profile ρ ε / ε ^ 2) /
          (profileClassFullEvidence profile ε / ε)) := by
      filter_upwards [hEpos, self_mem_nhdsWithin] with ε hE hε
      change 0 < ε at hε
      rw [profileClassPosteriorRootUnionProbability_bayes profile (ne_of_gt hE)]
      field_simp [ne_of_gt hε, ne_of_gt hE]
    exact hratio.congr' hidentity.symm
  · intro i
    exact profileClassPosteriorRootBox_div_epsilon_tendsto
      profile hρ hρδ hρhalf hc hcoercive i

/-- Every fixed root contributes a strictly positive rare posterior rate. -/
theorem profileClassSingleRootRareRate_pos
    (profile : PeriodicSimpleRootProfile) (i : RootLabel profile) :
    0 < isolatedCellCoefficient profile i /
      profileSheetFirstCoefficient profile :=
  div_pos (isolatedCellCoefficient_pos profile i)
    (profileSheetFirstCoefficient_pos profile)

end
end VPSP.N2ProfileClassSingleRootRarePosterior20260927

#print axioms VPSP.N2ProfileClassSingleRootRarePosterior20260927.profileClassPhysicalRootBoxMass_secondOrder_tendsto
#print axioms VPSP.N2ProfileClassSingleRootRarePosterior20260927.profileClassPosteriorRootBox_div_epsilon_tendsto
#print axioms VPSP.N2ProfileClassSingleRootRarePosterior20260927.exists_common_radius_rootUnion_and_eachRoot_rareRate
#print axioms VPSP.N2ProfileClassSingleRootRarePosterior20260927.profileClassSingleRootRareRate_pos
