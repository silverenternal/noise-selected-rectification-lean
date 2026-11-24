import Research.NoiseSelectedRectification.N2ProfileClassTwoTermPositivity20260927
import Research.NoiseSelectedRectification.N2GenericRarePosteriorPhysicalAllocation20260927

/-! Rare posterior probability for the actual periodic profile root union. -/

namespace VPSP.N2ProfileClassRarePosteriorRate20260927

open Filter Topology MeasureTheory Set
open VPSP.P1PeriodicCleanFibreClass
open VPSP.N2ProfileClassPhysicalCemetery20260927
open VPSP.N2ProfileClassFullEvidenceConsumer20260927
open VPSP.N2ProfileClassFullEvidenceFromGeometry20260927
open VPSP.N2ProfileClassTwoTermPositivity20260927
open VPSP.N2ProfileClassIsolatedSeries20260927
open VPSP.N2ProfileRootBoxCountableReassembly20260927
open VPSP.N2ProfileClassSheetSecondOrder20260927
open VPSP.N2GenericRarePosteriorPhysicalAllocation20260927
open VPSP.P2NSRSGaussianDensityPrior

noncomputable section

/-- Bayes probability of the literal physical root union. Both numerator and
denominator are integrals of the actual Gaussian-prior likelihood; the
denominator integrates over the entire ambient plane. -/
def profileClassPosteriorRootUnionProbability
    (profile : PeriodicSimpleRootProfile) (ρ ε : ℝ) : ℝ :=
  (∫ z in ⋃ r : profile.roots, ⋃ n : ℤ,
      profileClassRootBox profile ρ r n,
      profileClassDensity profile ε z ∂volume) /
    (∫ z : ℝ × ℝ, profileClassDensity profile ε z ∂volume)

theorem profileClassPosteriorRootUnionProbability_bayes
    (profile : PeriodicSimpleRootProfile) {ρ ε : ℝ}
    (hE : profileClassFullEvidence profile ε ≠ 0) :
    profileClassPosteriorRootUnionProbability profile ρ ε =
      profileClassPhysicalRootUnionMass profile ρ ε /
        profileClassFullEvidence profile ε := by
  unfold profileClassPosteriorRootUnionProbability
    profileClassPhysicalRootUnionMass profileClassFullEvidence
  have hC : standardGaussianNormalizingConstant 2 ≠ 0 :=
    ne_of_gt (standardGaussianNormalizingConstant_pos 2)
  have hden : (∫ z : ℝ × ℝ,
      profileClassDensity profile ε z ∂volume) ≠ 0 := by
    intro hz
    apply hE
    simp [profileClassFullEvidence, hz]
  field_simp [hC, hden]

theorem profileClassFullEvidence_eventually_pos
    (profile : PeriodicSimpleRootProfile) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      0 < profileClassFullEvidence profile ε := by
  have hfull := (profileClassFullEvidence_unconditional_twoTerm profile).2
  have hL := profileSheetFirstCoefficient_pos profile
  have hleading := leadingEvidence_of_twoTerm 1
    (profileClassFullEvidence profile) (profileSheetFirstCoefficient profile)
    (∑' i : RootLabel profile, isolatedCellCoefficient profile i)
    (by simpa only [pow_one, one_add_one_eq_two] using hfull)
  have hpositive : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      0 < profileClassFullEvidence profile ε / ε :=
    by simpa only [pow_one] using hleading.eventually (isOpen_Ioi.mem_nhds hL)
  filter_upwards [hpositive, self_mem_nhdsWithin] with ε hratio hε
  have hεpos : 0 < ε := hε
  have hmul := mul_pos hratio hεpos
  rwa [div_mul_cancel₀ _ (ne_of_gt hεpos)] at hmul

/-- The physical posterior assigns asymptotically order-ε probability to
the higher-codimension root family for every periodic simple-root profile. -/
theorem exists_profileClassPosteriorRootUnion_rareRate
    (profile : PeriodicSimpleRootProfile) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 4 ∧
      (∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        0 < profileClassFullEvidence profile ε) ∧
      Tendsto (fun ε : ℝ =>
        profileClassPosteriorRootUnionProbability profile ρ ε / ε)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((∑' i : RootLabel profile,
          isolatedCellCoefficient profile i) /
            profileSheetFirstCoefficient profile)) ∧
      0 < (∑' i : RootLabel profile,
        isolatedCellCoefficient profile i) /
          profileSheetFirstCoefficient profile := by
  obtain ⟨ρ, hρ, hρquarter, hroot⟩ :=
    exists_profileClassPhysicalRootUnionMass_secondOrder_limit profile
  have hEpos := profileClassFullEvidence_eventually_pos profile
  refine ⟨ρ, hρ, hρquarter, hEpos, ?_, ?_⟩
  · apply rarePosteriorRate_of_physical_partition 1
      (profileClassFullEvidence profile)
      (profileClassPhysicalSheetMass profile)
      (profileClassPhysicalRootUnionMass profile ρ)
      (profileClassPhysicalCemeteryMass profile ρ)
      (profileClassPosteriorRootUnionProbability profile ρ)
      (profileSheetFirstCoefficient profile) 0
      (∑' i : RootLabel profile, isolatedCellCoefficient profile i)
      (profileSheetFirstCoefficient_pos profile)
    · exact Filter.Eventually.of_forall fun ε =>
        profileClassFullEvidence_eq_threePieces profile hρquarter.le
    · simpa using
        profileClassPhysicalSheetMass_secondOrder_remainder_tendsto_zero profile
    · simpa using hroot
    · simpa using profileClassPhysicalCemeteryMass_secondOrder_tendsto_zero
        profile hρ
    · filter_upwards [hEpos] with ε hε
      exact profileClassPosteriorRootUnionProbability_bayes profile (ne_of_gt hε)
  · exact rarePosteriorRate_pos _ _ (profileSheetFirstCoefficient_pos profile)
      (isolatedTotalCoefficient_pos profile)

#print axioms VPSP.N2ProfileClassRarePosteriorRate20260927.exists_profileClassPosteriorRootUnion_rareRate

end
end VPSP.N2ProfileClassRarePosteriorRate20260927
