import Research.NoiseSelectedRectification.N3ProfileTangentialPhysicalAtomlessness20260927
import Research.NoiseSelectedRectification.N3ProfileWeightedPhysicalTwoTerm20260927
import Research.NoiseSelectedRectification.N2ProfileClassTwoTermPositivity20260927
import Research.NoiseSelectedRectification.P1PeriodicProfileGeometry

/-! Signed-measure realization of the tangential first-correction obstruction
at the entire countable physical root support. -/

namespace VPSP.N3ProfileTangentialSignedTVObstruction20260927

open MeasureTheory Set Filter Topology
open VPSP.P1PeriodicCleanFibreClass
open VPSP.N2ProfileRootBoxCountableReassembly20260927
open VPSP.N2ProfileClassIsolatedSeries20260927
open VPSP.N2ProfileClassTwoTermPositivity20260927
open VPSP.N2ProfileClassSheetSecondOrder20260927
open VPSP.N3ProfileClassPhysicalPosteriorBL20260927
open VPSP.N3ProfileTangentialCountableRootNull20260927
open VPSP.N3ProfileTangentialPhysicalAtomlessness20260927
open VPSP.N3ProfileWeightedPhysicalTwoTerm20260927

noncomputable section

def rootAtomicTangentialMeasure
    (profile : PeriodicSimpleRootProfile) : Measure ℝ :=
  Measure.sum fun i : RootLabel profile =>
    ENNReal.ofReal (isolatedCellCoefficient profile i) •
      Measure.dirac (profile.periodicRootPoint i.1.1 i.2)

theorem rootAtomicTangentialMeasure_rootSet
    (profile : PeriodicSimpleRootProfile) :
    rootAtomicTangentialMeasure profile (tangentialRootSet profile) =
      ENNReal.ofReal (∑' i : RootLabel profile,
        isolatedCellCoefficient profile i) := by
  have hS : MeasurableSet (tangentialRootSet profile) :=
    (tangentialRootSet_countable profile).measurableSet
  rw [rootAtomicTangentialMeasure, Measure.sum_apply _ hS]
  have hfun : (fun i : RootLabel profile =>
      (ENNReal.ofReal (isolatedCellCoefficient profile i) •
        Measure.dirac (profile.periodicRootPoint i.1.1 i.2))
        (tangentialRootSet profile)) =
      fun i => ENNReal.ofReal (isolatedCellCoefficient profile i) := by
    funext i
    rw [Measure.smul_apply,
      Measure.dirac_apply_of_mem (show
        profile.periodicRootPoint i.1.1 i.2 ∈ tangentialRootSet profile from
        ⟨i, rfl⟩)]
    simp
  rw [hfun]
  exact (ENNReal.ofReal_tsum_of_nonneg
    (fun i => (isolatedCellCoefficient_pos profile i).le)
    (summable_isolatedCellCoefficient profile)).symm

theorem rootAtomicTangentialMeasure_univ
    (profile : PeriodicSimpleRootProfile) :
    rootAtomicTangentialMeasure profile Set.univ =
      ENNReal.ofReal (∑' i : RootLabel profile,
        isolatedCellCoefficient profile i) := by
  rw [rootAtomicTangentialMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  exact (ENNReal.ofReal_tsum_of_nonneg
    (fun i => (isolatedCellCoefficient_pos profile i).le)
    (summable_isolatedCellCoefficient profile)).symm

instance rootAtomicTangentialMeasure_finite
    (profile : PeriodicSimpleRootProfile) :
    IsFiniteMeasure (rootAtomicTangentialMeasure profile) := by
  refine ⟨?_⟩
  rw [rootAtomicTangentialMeasure_univ]
  exact ENNReal.ofReal_lt_top

def sheetTangentialMeasure
    (profile : PeriodicSimpleRootProfile) : Measure ℝ :=
  (volume : Measure ℝ).withDensity fun s =>
    ENNReal.ofReal (profileSheetProbabilityDensity profile s)

theorem profileSheetProbabilityDensity_nonneg
    (profile : PeriodicSimpleRootProfile) (s : ℝ) :
    0 ≤ profileSheetProbabilityDensity profile s := by
  rw [profileSheetProbabilityDensity_explicit]
  apply div_nonneg (Real.exp_pos _).le
  apply mul_nonneg
  · exact mul_nonneg (Real.sqrt_nonneg _)
      (profileSheetFirstCoefficient_pos profile).le
  · exact Real.sqrt_nonneg _

theorem integrable_profileSheetProbabilityDensity
    (profile : PeriodicSimpleRootProfile) :
    Integrable (profileSheetProbabilityDensity profile) volume := by
  have hbase : Integrable (fun s : ℝ => Real.exp (-(s ^ 2) / 2)) volume := by
    convert integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num) using 1
    funext s
    congr 1
    ring
  let C := Real.sqrt (2 * Real.pi) * profileSheetFirstCoefficient profile
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos (Real.sqrt_pos.2 (by positivity))
      (profileSheetFirstCoefficient_pos profile)
  have hcont : Continuous (profileSheetProbabilityDensity profile) := by
    rw [show profileSheetProbabilityDensity profile = fun s =>
      Real.exp (-(s ^ 2) / 2) /
      (Real.sqrt (2 * Real.pi) * profileSheetFirstCoefficient profile *
        Real.sqrt (1 + profile.g s ^ 2)) from
      funext (profileSheetProbabilityDensity_explicit profile)]
    have hg : Continuous profile.g := profile.contDiff_three.continuous
    have hnumCont : Continuous (fun s : ℝ => Real.exp (-(s ^ 2) / 2)) := by
      fun_prop
    have hdenCont : Continuous (fun s : ℝ =>
        Real.sqrt (2 * Real.pi) * profileSheetFirstCoefficient profile *
          Real.sqrt (1 + profile.g s ^ 2)) := by
      fun_prop
    exact hnumCont.div hdenCont (fun s => ne_of_gt
      (mul_pos hC (Real.sqrt_pos.2 (by positivity))))
  apply (hbase.div_const C).mono' hcont.aestronglyMeasurable
  filter_upwards with s
  rw [Real.norm_eq_abs, abs_of_nonneg
    (profileSheetProbabilityDensity_nonneg profile s)]
  rw [profileSheetProbabilityDensity_explicit]
  have hR : 1 ≤ Real.sqrt (1 + profile.g s ^ 2) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + profile.g s ^ 2 by positivity),
      Real.sqrt_nonneg (1 + profile.g s ^ 2)]
  have hden : C ≤ C * Real.sqrt (1 + profile.g s ^ 2) := by
    nlinarith
  have hnum : 0 ≤ Real.exp (-(s ^ 2) / 2) := (Real.exp_pos _).le
  change Real.exp (-(s ^ 2) / 2) /
    (C * Real.sqrt (1 + profile.g s ^ 2)) ≤
      Real.exp (-(s ^ 2) / 2) / C
  exact div_le_div_of_nonneg_left hnum hC hden

instance sheetTangentialMeasure_finite
    (profile : PeriodicSimpleRootProfile) :
    IsFiniteMeasure (sheetTangentialMeasure profile) := by
  unfold sheetTangentialMeasure
  exact isFiniteMeasure_withDensity_ofReal
    (integrable_profileSheetProbabilityDensity profile).2

theorem sheetTangentialMeasure_rootSet_zero
    (profile : PeriodicSimpleRootProfile) :
    sheetTangentialMeasure profile (tangentialRootSet profile) = 0 := by
  unfold sheetTangentialMeasure
  exact (withDensity_absolutelyContinuous (volume : Measure ℝ)
    (fun s => ENNReal.ofReal (profileSheetProbabilityDensity profile s)))
    ((tangentialRootSet_countable profile).measure_zero _)

def signedFirstTangentialCorrection
    (profile : PeriodicSimpleRootProfile) : SignedMeasure ℝ :=
  (profileSheetFirstCoefficient profile)⁻¹ •
      (rootAtomicTangentialMeasure profile).toSignedMeasure -
    ((∑' i : RootLabel profile, isolatedCellCoefficient profile i) /
      profileSheetFirstCoefficient profile) •
      (sheetTangentialMeasure profile).toSignedMeasure

theorem signedFirstTangentialCorrection_rootSet
    (profile : PeriodicSimpleRootProfile) :
    signedFirstTangentialCorrection profile (tangentialRootSet profile) =
      (∑' i : RootLabel profile, isolatedCellCoefficient profile i) /
        profileSheetFirstCoefficient profile := by
  have hS : MeasurableSet (tangentialRootSet profile) :=
    (tangentialRootSet_countable profile).measurableSet
  simp only [signedFirstTangentialCorrection, sub_apply, smul_apply,
    Measure.toSignedMeasure_apply_measurable hS,
    rootAtomicTangentialMeasure_rootSet,
    sheetTangentialMeasure_rootSet_zero, measureReal_def]
  simp
  rw [ENNReal.toReal_ofReal (isolatedTotalCoefficient_pos profile).le]
  ring

/-- A genuine signed measure: the scaled difference of the actual physical
tangential posterior and the limiting sheet law, minus the candidate first
correction. -/
def scaledTangentialFirstVariationError
    (profile : PeriodicSimpleRootProfile) (ε : ℝ) : SignedMeasure ℝ :=
  ε⁻¹ •
      (((profilePhysicalPosteriorMeasure profile ε).map Prod.fst).toSignedMeasure -
        (sheetTangentialMeasure profile).toSignedMeasure) -
    signedFirstTangentialCorrection profile

/-- The entire physical root set gives an exact, positive-size obstruction
to scaled total-variation convergence. No coefficient-sum identity is
assumed; it follows from the project's summable root coefficients. -/
theorem scaledTangentialFirstVariationError_rootSet
    (profile : PeriodicSimpleRootProfile) (ε : ℝ) :
    scaledTangentialFirstVariationError profile ε profile.repeatedRoots =
      -((∑' i : RootLabel profile, isolatedCellCoefficient profile i) /
        profileSheetFirstCoefficient profile) := by
  rw [← tangentialRootSet_eq_repeatedRoots profile]
  have hS : MeasurableSet (tangentialRootSet profile) :=
    (tangentialRootSet_countable profile).measurableSet
  have hP : ((profilePhysicalPosteriorMeasure profile ε).map Prod.fst)
      (tangentialRootSet profile) = 0 := by
    rw [tangentialRootSet_eq_repeatedRoots]
    exact profilePhysicalPosterior_tangential_rootSet_zero profile ε
  simp only [scaledTangentialFirstVariationError, sub_apply, smul_apply,
    Measure.toSignedMeasure_apply_measurable hS,
    hP, sheetTangentialMeasure_rootSet_zero,
    measureReal_def, ENNReal.toReal_zero, smul_zero, sub_zero, zero_sub]
  exact congrArg (fun x : ℝ => -x)
    (signedFirstTangentialCorrection_rootSet profile)

theorem scaledTangentialFirstVariationError_rootSet_abs_pos
    (profile : PeriodicSimpleRootProfile) (ε : ℝ) :
    0 < |scaledTangentialFirstVariationError profile ε profile.repeatedRoots| := by
  rw [scaledTangentialFirstVariationError_rootSet, abs_neg]
  exact abs_pos.mpr (ne_of_gt (div_pos
    (isolatedTotalCoefficient_pos profile)
    (profileSheetFirstCoefficient_pos profile)))

/-- The vector-measure uniform set-evaluation bound (semivariation bound)
cannot decay: its value dominates the exact root-set discrepancy. -/
theorem scaledTangentialFirstVariationError_bound_lower
    (profile : PeriodicSimpleRootProfile) (ε : ℝ) :
    (∑' i : RootLabel profile, isolatedCellCoefficient profile i) /
      profileSheetFirstCoefficient profile ≤
        (scaledTangentialFirstVariationError profile ε).bound := by
  have hpos : 0 < (∑' i : RootLabel profile,
      isolatedCellCoefficient profile i) /
      profileSheetFirstCoefficient profile :=
    div_pos (isolatedTotalCoefficient_pos profile)
      (profileSheetFirstCoefficient_pos profile)
  calc
    _ = ‖scaledTangentialFirstVariationError profile ε profile.repeatedRoots‖ := by
      rw [scaledTangentialFirstVariationError_rootSet, Real.norm_eq_abs,
        abs_neg, abs_of_pos hpos]
    _ ≤ (scaledTangentialFirstVariationError profile ε).bound :=
      VectorMeasure.norm_apply_le_bound

theorem rootAtomicTangentialMeasure_integral
    (profile : PeriodicSimpleRootProfile) (φ : ℝ → ℝ) :
    (∫ s : ℝ, φ s ∂rootAtomicTangentialMeasure profile) =
      ∑' i : RootLabel profile,
        isolatedCellCoefficient profile i *
          φ (profile.periodicRootPoint i.1.1 i.2) := by
  unfold rootAtomicTangentialMeasure
  rw [MeasureTheory.integral_sum_dirac
    (c := fun i : RootLabel profile =>
      ENNReal.ofReal (isolatedCellCoefficient profile i))
    (x := fun i : RootLabel profile =>
      profile.periodicRootPoint i.1.1 i.2)
    (f := φ) (by intro i; exact ENNReal.ofReal_ne_top)]
  congr 1
  funext i
  rw [ENNReal.toReal_ofReal (isolatedCellCoefficient_pos profile i).le]
  rfl

theorem sheetTangentialMeasure_integral
    (profile : PeriodicSimpleRootProfile) (φ : ℝ → ℝ) :
    (∫ s : ℝ, φ s ∂sheetTangentialMeasure profile) =
      ∫ s : ℝ, profileSheetProbabilityDensity profile s * φ s ∂volume := by
  have hcont : Continuous (profileSheetProbabilityDensity profile) := by
    rw [show profileSheetProbabilityDensity profile = fun s =>
      Real.exp (-(s ^ 2) / 2) /
      (Real.sqrt (2 * Real.pi) * profileSheetFirstCoefficient profile *
        Real.sqrt (1 + profile.g s ^ 2)) from
      funext (profileSheetProbabilityDensity_explicit profile)]
    have hg : Continuous profile.g := profile.contDiff_three.continuous
    have hnum : Continuous (fun s : ℝ => Real.exp (-(s ^ 2) / 2)) := by fun_prop
    have hden : Continuous (fun s : ℝ =>
        Real.sqrt (2 * Real.pi) * profileSheetFirstCoefficient profile *
          Real.sqrt (1 + profile.g s ^ 2)) := by fun_prop
    exact hnum.div hden (fun s => ne_of_gt (mul_pos
      (mul_pos (Real.sqrt_pos.2 (by positivity))
        (profileSheetFirstCoefficient_pos profile))
      (Real.sqrt_pos.2 (by positivity))))
  have hmeas' : Measurable (fun s : ℝ =>
      ENNReal.ofReal (profileSheetProbabilityDensity profile s)) :=
    hcont.measurable.ennreal_ofReal
  have hfinite : ∀ᵐ s : ℝ ∂volume,
      ENNReal.ofReal (profileSheetProbabilityDensity profile s) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  unfold sheetTangentialMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hmeas' hfinite]
  apply integral_congr_ae
  filter_upwards with s
  rw [ENNReal.toReal_ofReal (profileSheetProbabilityDensity_nonneg profile s)]
  simp [smul_eq_mul]

/-- The signed correction's action on each unit-bounded continuous
tangential test is exactly the displayed atomic-minus-sheet formula. -/
theorem signedFirstTangentialCorrection_integral_unit
    (profile : PeriodicSimpleRootProfile) (φ : ℝ → ℝ)
    (hφ : Continuous φ) (hbound : ∀ s, ‖φ s‖ ≤ 1) :
    (∫ᵛ s, φ s ∂<•signedFirstTangentialCorrection profile) =
      (∑' i : RootLabel profile,
        isolatedCellCoefficient profile i *
          φ (profile.periodicRootPoint i.1.1 i.2)) /
          profileSheetFirstCoefficient profile -
      ((∑' i : RootLabel profile, isolatedCellCoefficient profile i) /
        profileSheetFirstCoefficient profile) *
          ∫ s : ℝ, profileSheetProbabilityDensity profile s * φ s ∂volume := by
  have hroot : Integrable φ (rootAtomicTangentialMeasure profile) :=
    Integrable.of_bound hφ.aestronglyMeasurable 1
      (Filter.Eventually.of_forall hbound)
  have hsheet : Integrable φ (sheetTangentialMeasure profile) :=
    Integrable.of_bound hφ.aestronglyMeasurable 1
      (Filter.Eventually.of_forall hbound)
  have hrootS : ((rootAtomicTangentialMeasure profile).toSignedMeasure).Integrable φ := by
    simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hroot
  have hsheetS : ((sheetTangentialMeasure profile).toSignedMeasure).Integrable φ := by
    simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hsheet
  rw [signedFirstTangentialCorrection,
    VectorMeasure.integral_sub_vectorMeasure
      (hrootS.smul_vectorMeasure _)
      (hsheetS.smul_vectorMeasure _),
    VectorMeasure.integral_smul_vectorMeasure,
    VectorMeasure.integral_smul_vectorMeasure,
    VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure,
    rootAtomicTangentialMeasure_integral,
    sheetTangentialMeasure_integral]
  simp only [smul_eq_mul]
  ring

/-- The signed measure is exactly the correction coefficient in the already
proved physical posterior first-variation theorem, for every unit-bounded
continuous tangential test. -/
theorem signedFirstTangentialCorrection_integral_eq_firstVariationCoefficient
    (profile : PeriodicSimpleRootProfile) (φ : ℝ → ℝ)
    (hφ : Continuous φ) (hbound : ∀ s, ‖φ s‖ ≤ 1) :
    (∫ᵛ s, φ s ∂<•signedFirstTangentialCorrection profile) =
      rootWeightedCoefficient profile (fun z : ℝ × ℝ => φ z.1) /
        profileSheetFirstCoefficient profile -
      (∑' i : RootLabel profile, isolatedCellCoefficient profile i) *
        sheetWeightedCoefficient profile (fun z : ℝ × ℝ => φ z.1) /
          profileSheetFirstCoefficient profile ^ 2 := by
  rw [signedFirstTangentialCorrection_integral_unit profile φ hφ hbound]
  have hsheet :
      (∫ s : ℝ, profileSheetProbabilityDensity profile s * φ s ∂volume) =
        sheetWeightedCoefficient profile (fun z : ℝ × ℝ => φ z.1) /
          profileSheetFirstCoefficient profile := by
    exact (profileSheetLimit_eq_probabilityDensityExpectation profile
      (hφ.comp continuous_fst)
      (by intro z; exact hbound z.1)).symm
  rw [hsheet]
  unfold rootWeightedCoefficient
  ring

theorem signedFirstTangentialCorrection_is_firstVariation_limit
    (profile : PeriodicSimpleRootProfile) (φ : ℝ → ℝ)
    (hφ : Continuous φ) (hbound : ∀ s, ‖φ s‖ ≤ 1) :
    Filter.Tendsto (fun ε : ℝ =>
      (profileClassPhysicalPosteriorExpectation profile ε
          (fun z : ℝ × ℝ => φ z.1) -
        sheetWeightedCoefficient profile (fun z : ℝ × ℝ => φ z.1) /
          profileSheetFirstCoefficient profile) / ε)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ᵛ s, φ s ∂<•signedFirstTangentialCorrection profile)) := by
  rw [signedFirstTangentialCorrection_integral_eq_firstVariationCoefficient
    profile φ hφ hbound]
  exact profileClassPhysicalPosterior_tangential_firstVariation profile φ hφ
    (by intro s; simpa only [Real.norm_eq_abs] using hbound s)

theorem profilePhysicalPosterior_tangential_integral_eq_expectation
    (profile : PeriodicSimpleRootProfile) (ε : ℝ) (φ : ℝ → ℝ)
    (hφ : Continuous φ) :
    (∫ s : ℝ, φ s ∂(profilePhysicalPosteriorMeasure profile ε).map Prod.fst) =
      profileClassPhysicalPosteriorExpectation profile ε
        (fun z : ℝ × ℝ => φ z.1) := by
  rw [integral_map measurable_fst.aemeasurable hφ.aestronglyMeasurable]
  exact profilePhysicalPosteriorMeasure_integral_eq_expectation profile ε _

/-- The weak first variation is now stated directly as convergence of the
true tangential posterior-measure integrals to the signed-measure integral. -/
theorem actualTangentialMeasure_firstVariation_limit_unit
    (profile : PeriodicSimpleRootProfile) (φ : ℝ → ℝ)
    (hφ : Continuous φ) (hbound : ∀ s, ‖φ s‖ ≤ 1) :
    Filter.Tendsto (fun ε : ℝ =>
      ((∫ s : ℝ, φ s ∂(profilePhysicalPosteriorMeasure profile ε).map Prod.fst) -
        ∫ s : ℝ, φ s ∂sheetTangentialMeasure profile) / ε)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ᵛ s, φ s ∂<•signedFirstTangentialCorrection profile)) := by
  have hsheet :
      (∫ s : ℝ, φ s ∂sheetTangentialMeasure profile) =
        sheetWeightedCoefficient profile (fun z : ℝ × ℝ => φ z.1) /
          profileSheetFirstCoefficient profile := by
    rw [sheetTangentialMeasure_integral]
    exact (profileSheetLimit_eq_probabilityDensityExpectation profile
      (hφ.comp continuous_fst)
      (by intro z; exact hbound z.1)).symm
  simp_rw [profilePhysicalPosterior_tangential_integral_eq_expectation
    profile _ φ hφ, hsheet]
  exact signedFirstTangentialCorrection_is_firstVariation_limit
    profile φ hφ hbound

/-- Every bounded continuous tangential test is covered by choosing any
strictly positive bound `M` on its absolute value. -/
theorem actualTangentialMeasure_firstVariation_limit_bounded
    (profile : PeriodicSimpleRootProfile) (φ : ℝ → ℝ)
    (hφ : Continuous φ) (M : ℝ) (hM : 0 < M)
    (hbound : ∀ s, ‖φ s‖ ≤ M) :
    Filter.Tendsto (fun ε : ℝ =>
      ((∫ s : ℝ, φ s ∂(profilePhysicalPosteriorMeasure profile ε).map Prod.fst) -
        ∫ s : ℝ, φ s ∂sheetTangentialMeasure profile) / ε)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ᵛ s, φ s ∂<•signedFirstTangentialCorrection profile)) := by
  let ψ : ℝ → ℝ := fun s => φ s / M
  have hψ : Continuous ψ := hφ.div_const M
  have hψbound : ∀ s, ‖ψ s‖ ≤ 1 := by
    intro s
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hM]
    exact (div_le_iff₀ hM).mpr (by simpa only [one_mul, Real.norm_eq_abs] using hbound s)
  have hlim := actualTangentialMeasure_firstVariation_limit_unit
    profile ψ hψ hψbound
  have hφeq : φ = fun s => M * ψ s := by
    funext s
    dsimp [ψ]
    field_simp [ne_of_gt hM]
  have hpost (ε : ℝ) :
      (∫ s : ℝ, φ s ∂(profilePhysicalPosteriorMeasure profile ε).map Prod.fst) =
        M * ∫ s : ℝ, ψ s ∂(profilePhysicalPosteriorMeasure profile ε).map Prod.fst := by
    rw [hφeq, integral_const_mul]
  have hsheet : (∫ s : ℝ, φ s ∂sheetTangentialMeasure profile) =
      M * ∫ s : ℝ, ψ s ∂sheetTangentialMeasure profile := by
    rw [hφeq, integral_const_mul]
  have hsigned : (∫ᵛ s, φ s ∂<•signedFirstTangentialCorrection profile) =
      M * ∫ᵛ s, ψ s ∂<•signedFirstTangentialCorrection profile := by
    rw [hφeq]
    change (∫ᵛ s, M • ψ s ∂<•signedFirstTangentialCorrection profile) =
      M • ∫ᵛ s, ψ s ∂<•signedFirstTangentialCorrection profile
    exact VectorMeasure.integral_fun_smul _ _ M ψ
  simp_rw [hpost, hsheet, hsigned]
  convert hlim.const_mul M using 1
  funext ε
  ring

#print axioms VPSP.N3ProfileTangentialSignedTVObstruction20260927.scaledTangentialFirstVariationError_rootSet
#print axioms VPSP.N3ProfileTangentialSignedTVObstruction20260927.scaledTangentialFirstVariationError_rootSet_abs_pos
#print axioms VPSP.N3ProfileTangentialSignedTVObstruction20260927.scaledTangentialFirstVariationError_bound_lower
#print axioms VPSP.N3ProfileTangentialSignedTVObstruction20260927.signedFirstTangentialCorrection_integral_eq_firstVariationCoefficient
#print axioms VPSP.N3ProfileTangentialSignedTVObstruction20260927.signedFirstTangentialCorrection_is_firstVariation_limit
#print axioms VPSP.N3ProfileTangentialSignedTVObstruction20260927.actualTangentialMeasure_firstVariation_limit_unit
#print axioms VPSP.N3ProfileTangentialSignedTVObstruction20260927.actualTangentialMeasure_firstVariation_limit_bounded

end
end VPSP.N3ProfileTangentialSignedTVObstruction20260927
