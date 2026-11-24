import Research.NoiseSelectedRectification.N3ProfileWeightedSheetAutomaticIntegrability20260927
import Research.NoiseSelectedRectification.N3ProfileRootUnionConditionalAtomicLaw20260927
import Research.NoiseSelectedRectification.N3GenericPosteriorFirstVariationAlgebra20260927

/-! Genuine two-term weighted Gaussian numerator for the periodic profile
class, assembled from the physical sheet, disjoint physical root boxes, and
the physical cemetery. The observable has a bounded continuous normal
derivative trace and a global uniform normal Lipschitz bound. -/

namespace VPSP.N3ProfileWeightedPhysicalTwoTerm20260927

open Filter Topology MeasureTheory Set
open VPSP.P1PeriodicCleanFibreClass
open VPSP.N2ProfileClassSheetSecondOrder20260927
open VPSP.N2ProfileClassFGeometry20260927
open VPSP.N2ProfileClassFullEvidenceConsumer20260927
open VPSP.N2ProfileClassTwoTermPositivity20260927
open VPSP.N2ProfileClassFullEvidenceFromGeometry20260927
open VPSP.N2ProfileClassIsolatedSeries20260927
open VPSP.N2ProfileClassPhysicalCemetery20260927
open VPSP.N2ProfileRootBoxCountableReassembly20260927
open VPSP.N3ProfileClassPhysicalPosteriorBL20260927
open VPSP.N3ProfileRootUnionConditionalAtomicLaw20260927
open VPSP.N3ProfileWeightedSheetDifferenceQuotient20260927
open VPSP.N3ProfileWeightedSheetAutomaticIntegrability20260927
open VPSP.N3GenericPosteriorFirstVariationAlgebra20260927
open VPSP.P2NSRSGaussianDensityPrior

noncomputable section

def physicalWeightedNumerator (profile : PeriodicSimpleRootProfile)
    (test : ℝ × ℝ → ℝ) (ε : ℝ) : ℝ :=
  standardGaussianNormalizingConstant 2 *
    ∫ z : ℝ × ℝ, profileClassDensity profile ε z * test z ∂volume

def sheetWeightedCoefficient (profile : PeriodicSimpleRootProfile)
    (test : ℝ × ℝ → ℝ) : ℝ :=
  standardGaussianNormalizingConstant 2 *
    ∫ p : ℝ × ℝ, weightedSheetLimit profile test p ∂volume

def rootWeightedCoefficient (profile : PeriodicSimpleRootProfile)
    (test : ℝ × ℝ → ℝ) : ℝ :=
  ∑' i : RootLabel profile, isolatedCellCoefficient profile i *
    test (profile.periodicRootPoint i.1.1 i.2, 1)

theorem weightedSheet_secondOrder_remainder_zero
    (profile : PeriodicSimpleRootProfile) (test : ℝ × ℝ → ℝ)
    (df : ℝ → ℝ) (htest : Continuous test) (hdf : Continuous df)
    {M D : ℝ} (hbound : ∀ z, |test z| ≤ M)
    (hdfbound : ∀ s, |df s| ≤ D)
    (hLip : ∀ s h : ℝ, |test (s, h) - test (s, 0)| ≤ D * |h|)
    (hderiv : ∀ s : ℝ, HasDerivAt (fun h : ℝ => test (s, h)) (df s) 0) :
    Tendsto (fun ε : ℝ =>
      (standardGaussianNormalizingConstant 2 *
          ∫ z in profileClassSheetStrip,
            profileClassDensity profile ε z * test z ∂volume -
        ε * sheetWeightedCoefficient profile test) / ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hq := (weightedProfileSheetDifferenceQuotient_integral_tendsto_zero_of_bounded_trace
    profile test df htest hdf hbound hdfbound hLip hderiv).const_mul
      (standardGaussianNormalizingConstant 2)
  have heq : (fun ε : ℝ =>
      (standardGaussianNormalizingConstant 2 *
          ∫ z in profileClassSheetStrip,
            profileClassDensity profile ε z * test z ∂volume -
        ε * sheetWeightedCoefficient profile test) / ε ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ,
          weightedProfileSheetDifferenceQuotient profile test ε p ∂volume) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    have hdensity : ∀ z : ℝ × ℝ,
        profileClassDensity profile ε z = profilePhysicalDensity profile ε z := by
      intro z
      unfold profileClassDensity profilePhysicalDensity
        VPSP.P2ProfileGaussianDensity.gaussianPrior
      congr 1
      ring
    have hintScaled : Integrable (weightedSheetDensity profile test ε) volume := by
      unfold weightedSheetDensity
      apply (integrable_sheetScaledDensity profile ε).mul_bdd
      · have hc : Continuous (fun p : ℝ × ℝ => test (p.1, ε * p.2)) := by
          apply htest.comp
          fun_prop
        exact hc.aestronglyMeasurable
      · filter_upwards with p
        simpa only [Real.norm_eq_abs] using hbound (p.1, ε * p.2)
    have hintLimit : Integrable (weightedSheetLimit profile test) volume := by
      unfold weightedSheetLimit
      apply (integrable_sheetLimit profile).mul_bdd
      · have hc : Continuous (fun p : ℝ × ℝ => test (p.1, 0)) := by
          apply htest.comp
          fun_prop
        exact hc.aestronglyMeasurable
      · filter_upwards with p
        simpa only [Real.norm_eq_abs] using hbound (p.1, 0)
    simp only [hdensity]
    change ((standardGaussianNormalizingConstant 2 *
        ∫ z in profileOpenSheetTube,
          profilePhysicalDensity profile ε z * test z ∂volume) -
        ε * sheetWeightedCoefficient profile test) / ε ^ 2 = _
    rw [physicalSheetWeightedMass_eq_scaled profile test hε]
    unfold sheetWeightedCoefficient weightedSheetLimit
    have hqint : (∫ p : ℝ × ℝ,
        weightedProfileSheetDifferenceQuotient profile test ε p ∂volume) =
        ((∫ p : ℝ × ℝ, weightedSheetDensity profile test ε p ∂volume) -
          ∫ p : ℝ × ℝ, sheetLimit profile p * test (p.1, 0) ∂volume) / ε := by
      have hpoint : (fun p : ℝ × ℝ =>
          weightedProfileSheetDifferenceQuotient profile test ε p) =
          fun p => (weightedSheetDensity profile test ε p -
            weightedSheetLimit profile test p) / ε := by
        funext p
        rw [weightedProfileSheetDifferenceQuotient_eq_weighted_sub
          profile test (ne_of_gt hε) p]
        rfl
      rw [hpoint, integral_div, integral_sub hintScaled hintLimit]
      rfl
    rw [hqint]
    field_simp [ne_of_gt hε]
  simpa using hq.congr' heq.symm

theorem exists_weightedRootUnion_secondOrder_limit
    (profile : PeriodicSimpleRootProfile) {test : ℝ × ℝ → ℝ}
    (htest : Continuous test) (hbound : ∀ z, ‖test z‖ ≤ 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 4 ∧
      Tendsto (fun ε : ℝ =>
        (standardGaussianNormalizingConstant 2 *
          ∫ z in ⋃ r : profile.roots, ⋃ n : ℤ,
            profileClassRootBox profile ρ r n,
            profileClassDensity profile ε z * test z ∂volume) / ε ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (rootWeightedCoefficient profile test)) := by
  obtain ⟨ρ, σ, δ, c, hρ, _hσ, _hδ, hc, _hρthird, hρδ,
    hρquarter, hρsep, hsep, hcoercive⟩ := exists_common_root_box_radius profile
  have hρhalf : ρ ≤ 1 / 2 := by linarith
  refine ⟨ρ, hρ, hρquarter, ?_⟩
  have hseries := isolatedWeightedScaledCellMass_tsum_tendsto profile
    htest hbound hρ hρδ hρhalf hc hcoercive
  have heq : (fun ε : ℝ =>
      (standardGaussianNormalizingConstant 2 *
        ∫ z in ⋃ r : profile.roots, ⋃ n : ℤ,
          profileClassRootBox profile ρ r n,
          profileClassDensity profile ε z * test z ∂volume) / ε ^ 2) =ᶠ[
        𝓝[>] (0 : ℝ)]
      (fun ε => ∑' i : RootLabel profile,
        isolatedWeightedScaledCellMass profile test ρ ε i) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    rw [← rootBoxFamily_union_eq_classRootUnion profile ρ]
    have hdensity : ∀ z : ℝ × ℝ,
        VPSP.N2ProfileClassIsolatedPhysicalCOV20260927.profilePhysicalDensity
          profile ε z * test z =
          standardGaussianNormalizingConstant 2 *
            (profileClassDensity profile ε z * test z) := by
      intro z
      rw [normalized_density_eq_classDensity profile ε z]
      ring
    rw [← integral_const_mul]
    simp only [← hdensity]
    rw [physicalRootUnion_weighted_eq_scaledSeries profile htest hbound
      hε hρ hρδ hρhalf hc hρsep hsep hcoercive]
    field_simp [ne_of_gt hε]
  simpa only [rootWeightedCoefficient] using hseries.congr' heq.symm

theorem weightedCemetery_secondOrder_tendsto_zero
    (profile : PeriodicSimpleRootProfile) {ρ : ℝ} (hρ : 0 < ρ)
    {test : ℝ × ℝ → ℝ} (htest : Continuous test)
    (hbound : ∀ z, ‖test z‖ ≤ 1) :
    Tendsto (fun ε : ℝ =>
      (standardGaussianNormalizingConstant 2 *
        ∫ z in (profileClassPhysicalRegion profile ρ)ᶜ,
          profileClassDensity profile ε z * test z ∂volume) / ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hmass := profileClassPhysicalCemeteryMass_secondOrder_tendsto_zero
    profile hρ
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    hmass
  · exact Filter.Eventually.of_forall fun ε => norm_nonneg _
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    rw [norm_div, norm_mul]
    simp only [Real.norm_eq_abs, abs_of_pos (pow_pos hε 2),
      abs_of_pos (standardGaussianNormalizingConstant_pos 2)]
    change _ ≤ profileClassPhysicalCemeteryMass profile ρ ε / ε ^ 2
    unfold profileClassPhysicalCemeteryMass
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (norm_weighted_setIntegral_le_mass profile ε _
          (measurableSet_profileClassPhysicalRegion profile ρ).compl
          htest hbound)
        (standardGaussianNormalizingConstant_pos 2).le) (pow_nonneg hε.le 2)

/-- This is the actual whole-plane Gaussian-prior weighted numerator. In
particular, the ε² coefficient is the root-box atomic functional; the sheet
has no ε² term for this class of observables. -/
theorem physicalWeightedNumerator_twoTerm
    (profile : PeriodicSimpleRootProfile) (test : ℝ × ℝ → ℝ)
    (df : ℝ → ℝ) (htest : Continuous test) (hdf : Continuous df)
    (hbound : ∀ z, ‖test z‖ ≤ 1)
    {D : ℝ} (hdfbound : ∀ s, |df s| ≤ D)
    (hLip : ∀ s h : ℝ, |test (s, h) - test (s, 0)| ≤ D * |h|)
    (hderiv : ∀ s : ℝ, HasDerivAt (fun h : ℝ => test (s, h)) (df s) 0) :
    Tendsto (fun ε : ℝ =>
      (physicalWeightedNumerator profile test ε -
        sheetWeightedCoefficient profile test * ε -
        rootWeightedCoefficient profile test * ε ^ 2) / ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨ρ, hρ, hρquarter, hroot⟩ :=
    exists_weightedRootUnion_secondOrder_limit profile htest hbound
  have hsheet := weightedSheet_secondOrder_remainder_zero
    profile test df htest hdf
    (M := 1) (by intro z; simpa only [Real.norm_eq_abs] using hbound z)
    hdfbound hLip hderiv
  have hcem := weightedCemetery_secondOrder_tendsto_zero profile hρ
    htest hbound
  have hrootrem : Tendsto (fun ε : ℝ =>
      (standardGaussianNormalizingConstant 2 *
        ∫ z in ⋃ r : profile.roots, ⋃ n : ℤ,
          profileClassRootBox profile ρ r n,
          profileClassDensity profile ε z * test z ∂volume) / ε ^ 2 -
        rootWeightedCoefficient profile test)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hroot.sub_const (rootWeightedCoefficient profile test)
  have hsum := (hsheet.add hrootrem).add hcem
  have heq : (fun ε : ℝ =>
      (physicalWeightedNumerator profile test ε -
        sheetWeightedCoefficient profile test * ε -
        rootWeightedCoefficient profile test * ε ^ 2) / ε ^ 2) =ᶠ[
          𝓝[>] (0 : ℝ)]
      (fun ε =>
        (standardGaussianNormalizingConstant 2 *
          ∫ z in profileClassSheetStrip,
            profileClassDensity profile ε z * test z ∂volume -
          ε * sheetWeightedCoefficient profile test) / ε ^ 2 +
        ((standardGaussianNormalizingConstant 2 *
          ∫ z in ⋃ r : profile.roots, ⋃ n : ℤ,
            profileClassRootBox profile ρ r n,
            profileClassDensity profile ε z * test z ∂volume) / ε ^ 2 -
          rootWeightedCoefficient profile test) +
        (standardGaussianNormalizingConstant 2 *
          ∫ z in (profileClassPhysicalRegion profile ρ)ᶜ,
          profileClassDensity profile ε z * test z ∂volume) / ε ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    unfold physicalWeightedNumerator
    rw [profileClass_weighted_integral_eq_threePieces profile hρquarter.le
      htest hbound]
    field_simp [ne_of_gt hε]
    ring
  simpa using hsum.congr' heq.symm

/-- First-order correction of the actual Gaussian-prior whole-plane
posterior expectation. The correction combines the atomic root functional
with the normalization loss from the positive second evidence coefficient. -/
theorem profileClassPhysicalPosterior_firstVariation
    (profile : PeriodicSimpleRootProfile) (test : ℝ × ℝ → ℝ)
    (df : ℝ → ℝ) (htest : Continuous test) (hdf : Continuous df)
    (hbound : ∀ z, ‖test z‖ ≤ 1)
    {D : ℝ} (hdfbound : ∀ s, |df s| ≤ D)
    (hLip : ∀ s h : ℝ, |test (s, h) - test (s, 0)| ≤ D * |h|)
    (hderiv : ∀ s : ℝ, HasDerivAt (fun h : ℝ => test (s, h)) (df s) 0) :
    Tendsto (fun ε : ℝ =>
      (profileClassPhysicalPosteriorExpectation profile ε test -
        sheetWeightedCoefficient profile test /
          profileSheetFirstCoefficient profile) / ε)
      (𝓝[>] (0 : ℝ))
      (𝓝 (rootWeightedCoefficient profile test /
          profileSheetFirstCoefficient profile -
        (∑' i : RootLabel profile, isolatedCellCoefficient profile i) *
          sheetWeightedCoefficient profile test /
          profileSheetFirstCoefficient profile ^ 2)) := by
  have hnum := physicalWeightedNumerator_twoTerm profile test df
    htest hdf hbound hdfbound hLip hderiv
  have hden := (profileClassFullEvidence_unconditional_twoTerm profile).2
  have hvar := posterior_firstVariation_of_twoTerm_numerator_and_evidence
    (profileClassFullEvidence profile)
    (physicalWeightedNumerator profile test)
    (profileSheetFirstCoefficient profile)
    (∑' i : RootLabel profile, isolatedCellCoefficient profile i)
    (sheetWeightedCoefficient profile test)
    (rootWeightedCoefficient profile test)
    (profileSheetFirstCoefficient_pos profile) hden hnum
  have heq : (fun ε : ℝ =>
      (profileClassPhysicalPosteriorExpectation profile ε test -
        sheetWeightedCoefficient profile test /
          profileSheetFirstCoefficient profile) / ε) =
      (fun ε =>
        ((physicalWeightedNumerator profile test ε /
            profileClassFullEvidence profile ε) -
          sheetWeightedCoefficient profile test /
            profileSheetFirstCoefficient profile) / ε) := by
    funext ε
    rw [profileClassPhysicalPosteriorExpectation_normalized]
    rfl
  rw [heq]
  exact hvar

/-- Every bounded continuous tangential observable has an actual first-order
posterior correction, with no differentiability assumption on the tangential
variable. -/
theorem profileClassPhysicalPosterior_tangential_firstVariation
    (profile : PeriodicSimpleRootProfile) (φ : ℝ → ℝ)
    (hφ : Continuous φ) (hbound : ∀ s, |φ s| ≤ 1) :
    Tendsto (fun ε : ℝ =>
      (profileClassPhysicalPosteriorExpectation profile ε
          (fun z : ℝ × ℝ => φ z.1) -
        sheetWeightedCoefficient profile (fun z : ℝ × ℝ => φ z.1) /
          profileSheetFirstCoefficient profile) / ε)
      (𝓝[>] (0 : ℝ))
      (𝓝 (rootWeightedCoefficient profile (fun z : ℝ × ℝ => φ z.1) /
          profileSheetFirstCoefficient profile -
        (∑' i : RootLabel profile, isolatedCellCoefficient profile i) *
          sheetWeightedCoefficient profile (fun z : ℝ × ℝ => φ z.1) /
          profileSheetFirstCoefficient profile ^ 2)) := by
  apply profileClassPhysicalPosterior_firstVariation profile
    (fun z : ℝ × ℝ => φ z.1) (fun _ => (0 : ℝ))
    (D := 0)
  · exact hφ.comp continuous_fst
  · exact continuous_const
  · intro z
    simpa only [Real.norm_eq_abs] using hbound z.1
  · intro s
    norm_num
  · intro s h
    simp
  · intro s
    simpa using (hasDerivAt_const (x := (0 : ℝ)) (φ s))

#print axioms VPSP.N3ProfileWeightedPhysicalTwoTerm20260927.physicalWeightedNumerator_twoTerm
#print axioms VPSP.N3ProfileWeightedPhysicalTwoTerm20260927.profileClassPhysicalPosterior_firstVariation
#print axioms VPSP.N3ProfileWeightedPhysicalTwoTerm20260927.profileClassPhysicalPosterior_tangential_firstVariation

end
end VPSP.N3ProfileWeightedPhysicalTwoTerm20260927
