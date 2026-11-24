import Research.NoiseSelectedRectification.N3ProfileTangentialPhysicalAtomlessness20260927
import Research.NoiseSelectedRectification.N3ProfileTangentialSignedTVObstruction20260927

/-! The ambient physical posterior has a sharp topology boundary: every
positive-noise law has a planar density, whereas the weak limit lives on the
zero-thickness sheet. -/

namespace VPSP.N3ProfileAmbientTVBoundary20260927

open MeasureTheory Set Filter Topology
open scoped ENNReal
open VPSP.P1PeriodicCleanFibreClass
open VPSP.N3ProfileClassPhysicalPosteriorBL20260927
open VPSP.N3ProfileTangentialPhysicalAtomlessness20260927
open VPSP.N3ProfileTangentialSignedTVObstruction20260927
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.N2ProfileClassSheetSecondOrder20260927

noncomputable section

def zeroSheet : Set (ℝ × ℝ) := Set.univ ×ˢ ({0} : Set ℝ)

theorem zeroSheet_measurable : MeasurableSet zeroSheet := by
  unfold zeroSheet
  exact MeasurableSet.univ.prod (measurableSet_singleton 0)

theorem volume_zeroSheet : (volume : Measure (ℝ × ℝ)) zeroSheet = 0 := by
  rw [zeroSheet, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
  simp

theorem physicalPosterior_zeroSheet (profile : PeriodicSimpleRootProfile)
    (ε : ℝ) : profilePhysicalPosteriorMeasure profile ε zeroSheet = 0 := by
  exact (withDensity_absolutelyContinuous (volume : Measure (ℝ × ℝ)) _)
    volume_zeroSheet

def ambientSheetLimit (profile : PeriodicSimpleRootProfile) : Measure (ℝ × ℝ) :=
  (sheetTangentialMeasure profile).map fun s : ℝ => (s, (0 : ℝ))

theorem sheetTangentialMeasure_univ (profile : PeriodicSimpleRootProfile) :
    sheetTangentialMeasure profile Set.univ = 1 := by
  unfold sheetTangentialMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_profileSheetProbabilityDensity profile)
      (Filter.Eventually.of_forall (profileSheetProbabilityDensity_nonneg profile)),
    profileSheetProbabilityDensity_integral_one]
  norm_num

instance ambientSheetLimit_probability (profile : PeriodicSimpleRootProfile) :
    IsProbabilityMeasure (ambientSheetLimit profile) := by
  haveI : IsProbabilityMeasure (sheetTangentialMeasure profile) :=
    ⟨sheetTangentialMeasure_univ profile⟩
  unfold ambientSheetLimit
  exact Measure.isProbabilityMeasure_map
    (show AEMeasurable (fun s : ℝ => (s, (0 : ℝ)))
      (sheetTangentialMeasure profile) from (by fun_prop :
        Measurable fun s : ℝ => (s, (0 : ℝ))).aemeasurable)

theorem ambientSheetLimit_zeroSheet (profile : PeriodicSimpleRootProfile) :
    ambientSheetLimit profile zeroSheet = 1 := by
  unfold ambientSheetLimit
  rw [Measure.map_apply (by fun_prop : Measurable fun s : ℝ => (s, (0 : ℝ)))
    zeroSheet_measurable]
  have hpre : (fun s : ℝ => (s, (0 : ℝ))) ⁻¹' zeroSheet = Set.univ := by
    ext s
    simp [zeroSheet]
  rw [hpre, sheetTangentialMeasure_univ]

theorem physicalPosterior_mutuallySingular_ambientSheetLimit
    (profile : PeriodicSimpleRootProfile) (ε : ℝ) :
    (profilePhysicalPosteriorMeasure profile ε).MutuallySingular
      (ambientSheetLimit profile) := by
  refine ⟨zeroSheet, zeroSheet_measurable,
    physicalPosterior_zeroSheet profile ε, ?_⟩
  have htotal : ambientSheetLimit profile Set.univ = 1 :=
    measure_univ
  have hsheet := ambientSheetLimit_zeroSheet profile
  have hsum := measure_add_measure_compl (μ := ambientSheetLimit profile)
    zeroSheet_measurable
  rw [hsheet, htotal] at hsum
  simpa using hsum

/-- The Jordan positive and negative parts of the ambient difference are
exactly the two probability measures. Thus this is the full variation
measure, not merely an eventwise lower bound. -/
theorem physicalPosterior_signedDifference_totalVariation
    (profile : PeriodicSimpleRootProfile) (ε : ℝ) :
    ((profilePhysicalPosteriorMeasure profile ε).toSignedMeasure -
        (ambientSheetLimit profile).toSignedMeasure).totalVariation =
      profilePhysicalPosteriorMeasure profile ε + ambientSheetLimit profile := by
  let j : JordanDecomposition (ℝ × ℝ) :=
    ⟨profilePhysicalPosteriorMeasure profile ε,
      ambientSheetLimit profile,
      physicalPosterior_mutuallySingular_ambientSheetLimit profile ε⟩
  have hj : (profilePhysicalPosteriorMeasure profile ε).toSignedMeasure -
      (ambientSheetLimit profile).toSignedMeasure = j.toSignedMeasure := rfl
  change ((profilePhysicalPosteriorMeasure profile ε).toSignedMeasure -
    (ambientSheetLimit profile).toSignedMeasure).totalVariation = _
  rw [SignedMeasure.totalVariation, SignedMeasure.toJordanDecomposition_eq hj]

theorem physicalPosterior_fullVariation_mass_two
    (profile : PeriodicSimpleRootProfile) (ε : ℝ) :
    (((profilePhysicalPosteriorMeasure profile ε).toSignedMeasure -
      (ambientSheetLimit profile).toSignedMeasure).totalVariation) Set.univ = 2 := by
  rw [physicalPosterior_signedDifference_totalVariation, Measure.add_apply]
  haveI : IsProbabilityMeasure (profilePhysicalPosteriorMeasure profile ε) :=
    profilePhysicalPosteriorMeasure_isProbability profile ε
  rw [measure_univ, measure_univ]
  norm_num

/-- Probability-TV is half the full variation mass. -/
theorem physicalPosterior_probabilityTV_one
    (profile : PeriodicSimpleRootProfile) (ε : ℝ) :
    (1 / 2 : ℝ≥0∞) *
      ((((profilePhysicalPosteriorMeasure profile ε).toSignedMeasure -
        (ambientSheetLimit profile).toSignedMeasure).totalVariation) Set.univ) = 1 := by
  rw [physicalPosterior_fullVariation_mass_two]
  simpa [one_div] using
    (ENNReal.inv_mul_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num))

theorem ambientSheetLimit_integral (profile : PeriodicSimpleRootProfile)
    {test : ℝ × ℝ → ℝ} (htest : Continuous test)
    (_hbound : ∀ z, ‖test z‖ ≤ 1) :
    (∫ z : ℝ × ℝ, test z ∂ambientSheetLimit profile) =
      ∫ s : ℝ, profileSheetProbabilityDensity profile s * test (s, 0) ∂volume := by
  unfold ambientSheetLimit sheetTangentialMeasure
  rw [integral_map_of_stronglyMeasurable
    (by fun_prop : Measurable fun s : ℝ => (s, (0 : ℝ)))
    htest.stronglyMeasurable]
  rw [integral_withDensity_eq_integral_toReal_smul]
  · congr 1
    funext s
    rw [ENNReal.toReal_ofReal (profileSheetProbabilityDensity_nonneg profile s)]
    simp [smul_eq_mul]
  · have hg : Continuous profile.g := profile.contDiff_three.continuous
    rw [show (fun s : ℝ => ENNReal.ofReal (profileSheetProbabilityDensity profile s)) =
      fun s => ENNReal.ofReal (Real.exp (-(s ^ 2) / 2) /
        (Real.sqrt (2 * Real.pi) * profileSheetFirstCoefficient profile *
          Real.sqrt (1 + profile.g s ^ 2))) from by
            funext s
            rw [profileSheetProbabilityDensity_explicit]]
    fun_prop
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

theorem physicalPosterior_unitBL_tendsto_ambientSheetLimit
    (profile : PeriodicSimpleRootProfile)
    {test : ℝ × ℝ → ℝ} (htest : IsUnitBoundedLipschitz test) :
    Tendsto (fun ε : ℝ =>
      ∫ z : ℝ × ℝ, test z ∂profilePhysicalPosteriorMeasure profile ε)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ z : ℝ × ℝ, test z ∂ambientSheetLimit profile)) := by
  rw [ambientSheetLimit_integral profile htest.2.continuous htest.1]
  simpa only [profilePhysicalPosteriorMeasure_integral_eq_expectation] using
    profileClassPhysicalPosterior_unitBL_density_limit profile htest

#print axioms VPSP.N3ProfileAmbientTVBoundary20260927.physicalPosterior_mutuallySingular_ambientSheetLimit
#print axioms VPSP.N3ProfileAmbientTVBoundary20260927.physicalPosterior_fullVariation_mass_two
#print axioms VPSP.N3ProfileAmbientTVBoundary20260927.physicalPosterior_probabilityTV_one
#print axioms VPSP.N3ProfileAmbientTVBoundary20260927.physicalPosterior_unitBL_tendsto_ambientSheetLimit

end
end VPSP.N3ProfileAmbientTVBoundary20260927
