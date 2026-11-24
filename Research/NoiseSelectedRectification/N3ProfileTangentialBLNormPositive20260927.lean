import Research.NoiseSelectedRectification.N3ProfileTangentialExactBLAsymptotic20260927
import Research.NoiseSelectedRectification.N3ProfileTangentialSignedTVObstruction20260927

namespace VPSP.N3ProfileTangentialBLNormPositive20260927

open Set MeasureTheory
open VPSP.P1PeriodicCleanFibreClass
open VPSP.N2ProfileRootBoxCountableReassembly20260927
open VPSP.N2ProfileClassIsolatedSeries20260927
open VPSP.N2ProfileClassTwoTermPositivity20260927
open VPSP.N2ProfileClassSheetSecondOrder20260927
open VPSP.N3ProfileWeightedPhysicalTwoTerm20260927
open VPSP.N3ProfileClassPhysicalPosteriorBL20260927
open VPSP.N3ProfileUniformFirstVariationCoefficientBounds20260927
open VPSP.N3ProfileTangentialCountableRootNull20260927
open VPSP.N3ProfileTangentialSignedTVObstruction20260927
open VPSP.N3ProfileTangentialExactBLAsymptotic20260927
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.P2NSRSGaussianDensityPrior

noncomputable section

private theorem roots_closed (profile : PeriodicSimpleRootProfile) :
    IsClosed (tangentialRootSet profile) := by
  rw [tangentialRootSet_eq_repeatedRoots]
  have h : profile.repeatedRoots = profile.g ⁻¹' {0} := by
    ext x
    simp [profile.mem_repeatedRoots_iff]
  rw [h]
  exact isClosed_singleton.preimage profile.contDiff_three.continuous

private theorem roots_nonempty (profile : PeriodicSimpleRootProfile) :
    (tangentialRootSet profile).Nonempty := by
  obtain ⟨r, hr⟩ := profile.roots_nonempty
  exact ⟨profile.periodicRootPoint r 0, ⟨(⟨r, hr⟩, 0), rfl⟩⟩

private def rootDistanceTest (profile : PeriodicSimpleRootProfile) (s : ℝ) : ℝ :=
  min (Metric.infDist s (tangentialRootSet profile)) 1

private theorem rootDistanceTest_lipschitz (profile : PeriodicSimpleRootProfile) :
    LipschitzWith 1 (rootDistanceTest profile) := by
  exact (Metric.lipschitz_infDist_pt _).min_const 1

private theorem rootDistanceTest_unitBL (profile : PeriodicSimpleRootProfile) :
    IsUnitBoundedLipschitz (fun z : ℝ × ℝ => rootDistanceTest profile z.1) := by
  constructor
  · intro z
    have hnonneg : 0 ≤ rootDistanceTest profile z.1 :=
      le_min Metric.infDist_nonneg (by norm_num)
    have hle : rootDistanceTest profile z.1 ≤ 1 := min_le_right _ _
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hle
  · apply LipschitzWith.of_dist_le_mul
    intro z w
    calc
      dist (rootDistanceTest profile z.1) (rootDistanceTest profile w.1)
          ≤ dist z.1 w.1 := by simpa using (rootDistanceTest_lipschitz profile).dist_le_mul z.1 w.1
      _ ≤ dist z w := by rw [Prod.dist_eq]; exact le_max_left _ _
      _ = (1 : ℝ) * dist z w := by ring

private theorem rootDistanceTest_root (profile : PeriodicSimpleRootProfile)
    (i : RootLabel profile) :
    rootDistanceTest profile (profile.periodicRootPoint i.1.1 i.2) = 0 := by
  unfold rootDistanceTest
  rw [Metric.infDist_zero_of_mem (show _ ∈ tangentialRootSet profile from ⟨i, rfl⟩)]
  norm_num

private theorem rootDistanceTest_sheet_pos (profile : PeriodicSimpleRootProfile) :
    0 < ∫ s : ℝ, profileSheetProbabilityDensity profile s *
      rootDistanceTest profile s ∂volume := by
  have hnot : tangentialRootSet profile ≠ Set.univ := by
    intro h
    exact Set.not_countable_univ (h ▸ tangentialRootSet_countable profile)
  obtain ⟨x, hx⟩ : (tangentialRootSet profile)ᶜ.Nonempty := Set.nonempty_compl.mpr hnot
  have hdist : 0 < Metric.infDist x (tangentialRootSet profile) :=
    ((roots_closed profile).notMem_iff_infDist_pos (roots_nonempty profile)).mp hx
  have htestpos : 0 < rootDistanceTest profile x := lt_min hdist (by norm_num)
  have hcont : Continuous (fun s : ℝ => profileSheetProbabilityDensity profile s *
      rootDistanceTest profile s) := by
    have hdensity : Continuous (profileSheetProbabilityDensity profile) := by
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
        (mul_pos (mul_pos (Real.sqrt_pos.2 (by positivity))
          (profileSheetFirstCoefficient_pos profile))
          (Real.sqrt_pos.2 (by positivity))))
    exact hdensity.mul (rootDistanceTest_lipschitz profile).continuous
  have hint : Integrable (fun s : ℝ => profileSheetProbabilityDensity profile s *
      rootDistanceTest profile s) volume := by
    apply (integrable_profileSheetProbabilityDensity profile).mul_bdd
    · exact (rootDistanceTest_lipschitz profile).continuous.aestronglyMeasurable
    · filter_upwards with s
      have hnonneg : 0 ≤ rootDistanceTest profile s :=
        le_min Metric.infDist_nonneg (by norm_num)
      have hle : rootDistanceTest profile s ≤ 1 := min_le_right _ _
      simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hle
  apply integral_pos_of_integrable_nonneg_nonzero hcont hint
  · intro s
    exact mul_nonneg (profileSheetProbabilityDensity_nonneg profile s)
      (le_min Metric.infDist_nonneg (by norm_num))
  · exact ne_of_gt (mul_pos (by
      rw [profileSheetProbabilityDensity_explicit]
      apply div_pos (Real.exp_pos _)
      exact mul_pos (mul_pos (Real.sqrt_pos.2 (by positivity))
        (profileSheetFirstCoefficient_pos profile))
        (Real.sqrt_pos.2 (by positivity))) htestpos)

private theorem firstCorrection_bdd_local (profile : PeriodicSimpleRootProfile) :
    BddAbove (Set.range (fun φ : UnitTangentialBL => |firstCorrection profile φ|)) := by
  let L := profileSheetFirstCoefficient profile
  let A := ∑' i : RootLabel profile, isolatedCellCoefficient profile i
  have hL : 0 < L := profileSheetFirstCoefficient_pos profile
  have hA : 0 ≤ A := (isolatedTotalCoefficient_pos profile).le
  refine ⟨A / L + A / L, ?_⟩
  rintro x ⟨φ, rfl⟩
  rcases profile_firstVariation_coefficients_unitBL_bounded profile φ.2.2
    with ⟨hsheet, hroot⟩
  dsimp [firstCorrection]
  have h1 : |rootWeightedCoefficient profile
      (fun z : ℝ × ℝ => φ.1 z.1) / L| ≤ A / L := by
    rw [abs_div, abs_of_pos hL]
    exact div_le_div_of_nonneg_right hroot hL.le
  have h2 : |A * sheetWeightedCoefficient profile
      (fun z : ℝ × ℝ => φ.1 z.1) / L ^ 2| ≤ A / L := by
    rw [abs_div, abs_mul, abs_of_nonneg hA, abs_of_pos (sq_pos_of_pos hL)]
    apply (div_le_iff₀ (sq_pos_of_pos hL)).2
    have hh := mul_le_mul_of_nonneg_left hsheet hA
    dsimp [L] at *
    calc
      A * |sheetWeightedCoefficient profile
          (fun z : ℝ × ℝ => φ.1 z.1)| ≤ A * L := hh
      _ = A / L * L ^ 2 := by field_simp
  exact (abs_sub _ _).trans (add_le_add h1 h2)

 theorem tangentialFirstCorrectionBLNorm_pos (profile : PeriodicSimpleRootProfile) :
    0 < tangentialFirstCorrectionBLNorm profile := by
  let φ : UnitTangentialBL := ⟨rootDistanceTest profile,
    (rootDistanceTest_lipschitz profile).continuous,
    rootDistanceTest_unitBL profile⟩
  have hroot : rootWeightedCoefficient profile (fun z : ℝ × ℝ => φ.1 z.1) = 0 := by
    unfold rootWeightedCoefficient
    simp [φ, rootDistanceTest_root]
  have hsheet : 0 < sheetWeightedCoefficient profile
      (fun z : ℝ × ℝ => φ.1 z.1) := by
    have h := profileSheetLimit_eq_probabilityDensityExpectation profile
      (φ.2.1.comp continuous_fst) (by intro z; exact φ.2.2.1 z)
    dsimp [φ] at h ⊢
    rw [div_eq_iff (ne_of_gt (profileSheetFirstCoefficient_pos profile))] at h
    have hs := rootDistanceTest_sheet_pos profile
    change 0 < standardGaussianNormalizingConstant 2 *
      ∫ p : ℝ × ℝ, weightedSheetLimit profile
        (fun z : ℝ × ℝ => rootDistanceTest profile z.1) p ∂volume
    simpa only [Function.comp_def] using
      (h.symm ▸ mul_pos hs (profileSheetFirstCoefficient_pos profile))
  have hfirst : firstCorrection profile φ < 0 := by
    dsimp [firstCorrection]
    rw [hroot, zero_div, zero_sub]
    exact neg_lt_zero.mpr (div_pos
      (mul_pos (isolatedTotalCoefficient_pos profile) hsheet)
      (sq_pos_of_pos (profileSheetFirstCoefficient_pos profile)))
  have hle : |firstCorrection profile φ| ≤ tangentialFirstCorrectionBLNorm profile :=
    le_csSup (firstCorrection_bdd_local profile) ⟨φ, rfl⟩
  exact (abs_pos.mpr (ne_of_lt hfirst)).trans_le hle

end
end VPSP.N3ProfileTangentialBLNormPositive20260927

#print axioms VPSP.N3ProfileTangentialBLNormPositive20260927.tangentialFirstCorrectionBLNorm_pos
