import Research.NoiseSelectedRectification.P1TwoVariableTubeJacobian
import Research.NoiseSelectedRectification.P2ProfileSheetEvidence

/-!
# Exact physical selected-sheet change of variables

The sheet rescaling is an affine ambient bijection with determinant
`epsilon`.  This module records the set-integral identity separately from the
analytic dominated-convergence kernel, so an evidence factor cannot be lost
inside a proxy density.
-/

namespace VPSP.P2ProfileSheetChangeOfVariables

open Filter Topology MeasureTheory Set
open VPSP.P1TwoVariableTubeJacobian
open VPSP.P2UniformlySeparatedSheetRescaling
open VPSP.P2ProfileSheetEvidence

noncomputable section

/-- The physical closed strip corresponding exactly to the closed coordinate
window used in the dominated-convergence kernel. -/
def closedProfileSheetTube : Set (ℝ × ℝ) := {z | |z.2| ≤ 1 / 2}

/-- Constant derivative of the true sheet rescaling `(s,u) ↦ (s,epsilon*u)`.
-/
def sheetRescalingDerivative (epsilon : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![1, 0; 0, epsilon]).toContinuousLinearMap

theorem hasFDerivAt_sheetRescaling (epsilon : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (sheetRescaling epsilon) (sheetRescalingDerivative epsilon) p := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hsecond : HasFDerivAt (fun q : ℝ × ℝ => epsilon * q.2)
      (epsilon • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa [smul_eq_mul] using hsnd.const_mul epsilon
  unfold sheetRescaling sheetRescalingDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert HasFDerivAt.prodMk hfst hsecond using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro w
  apply Prod.ext <;> simp [smul_eq_mul]

theorem sheetRescalingDerivative_det (epsilon : ℝ) :
    (sheetRescalingDerivative epsilon).det = epsilon := by
  unfold sheetRescalingDerivative
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

theorem sheetRescaling_bijective {epsilon : ℝ} (hepsilon : epsilon ≠ 0) :
    Function.Bijective (sheetRescaling epsilon) := by
  constructor
  · intro p q hpq
    have hfst : p.1 = q.1 := by
      simpa [sheetRescaling] using congrArg Prod.fst hpq
    have hsnd : epsilon * p.2 = epsilon * q.2 := by
      simpa [sheetRescaling] using congrArg Prod.snd hpq
    exact Prod.ext hfst (mul_left_cancel₀ hepsilon hsnd)
  · intro z
    refine ⟨(z.1, z.2 / epsilon), ?_⟩
    apply Prod.ext
    · rfl
    · exact mul_div_cancel₀ z.2 hepsilon

theorem sheetRescaling_image_rescaledWindow {epsilon : ℝ} (hepsilon : epsilon ≠ 0) :
    sheetRescaling epsilon '' profileSheetRescaledWindow epsilon = closedProfileSheetTube := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro hz
    refine ⟨(z.1, z.2 / epsilon), ?_, ?_⟩
    · change |epsilon * (z.2 / epsilon)| ≤ 1 / 2
      rw [mul_div_cancel₀ _ hepsilon]
      exact hz
    · apply Prod.ext
      · rfl
      · exact mul_div_cancel₀ z.2 hepsilon

/-- Exact physical set-integral formula for the sheet rescaling on every
measurable coordinate set.  It is an ambient change of variables, not a
formal quotient or a limiting statement. -/
theorem integralOn_image_sheetRescaling_eq
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) (f : ℝ × ℝ → ℝ) :
    ∫ z in sheetRescaling epsilon '' s, f z ∂volume =
      epsilon * ∫ p in s, f (sheetRescaling epsilon p) ∂volume := by
  have hchange := integralOn_image_eq_integralOn_abs_det_fderiv_mul
    (sheetRescaling epsilon) (fun _ => sheetRescalingDerivative epsilon) s hs
    (fun p _ => (hasFDerivAt_sheetRescaling epsilon p).hasFDerivWithinAt)
    ((sheetRescaling_bijective (ne_of_gt hepsilon)).injective.injOn) f
  calc
    ∫ z in sheetRescaling epsilon '' s, f z ∂volume =
      ∫ p in s, |(sheetRescalingDerivative epsilon).det| * f (sheetRescaling epsilon p) ∂volume := hchange
    _ = ∫ p in s, epsilon * f (sheetRescaling epsilon p) ∂volume := by
      apply setIntegral_congr_fun hs
      intro p _
      rw [sheetRescalingDerivative_det, abs_of_pos hepsilon]
    _ = epsilon * ∫ p in s, f (sheetRescaling epsilon p) ∂volume := by
      rw [integral_const_mul]

/-- The exact evidence-scale identity for the real density on the closed
physical sheet strip. -/
theorem closedProfileSheetTube_integral_eq_epsilon_mul_rescaled
    (profile : VPSP.P1UniformlySeparatedCleanFibreClass.UniformlySeparatedSimpleRootProfile)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∫ z in closedProfileSheetTube, VPSP.P2ProfileGaussianDensity.profileDensity profile epsilon z ∂volume =
      epsilon * ∫ p : ℝ × ℝ, profileSheetRescaledDensity profile epsilon p ∂volume := by
  have hs : MeasurableSet (profileSheetRescaledWindow epsilon) :=
    measurableSet_profileSheetRescaledWindow epsilon
  have hcov := integralOn_image_sheetRescaling_eq hepsilon
    (profileSheetRescaledWindow epsilon) hs (VPSP.P2ProfileGaussianDensity.profileDensity profile epsilon)
  rw [sheetRescaling_image_rescaledWindow (ne_of_gt hepsilon)] at hcov
  calc
    ∫ z in closedProfileSheetTube, VPSP.P2ProfileGaussianDensity.profileDensity profile epsilon z ∂volume =
      epsilon * ∫ p in profileSheetRescaledWindow epsilon,
        VPSP.P2ProfileGaussianDensity.profileDensity profile epsilon (sheetRescaling epsilon p) ∂volume := hcov
    _ = epsilon * ∫ p : ℝ × ℝ, profileSheetRescaledDensity profile epsilon p ∂volume := by
      congr 1
      unfold profileSheetRescaledDensity
      symm
      exact MeasureTheory.integral_indicator hs

/-- The physical selected-sheet evidence has a genuine first-order limit for
the nonperiodic profile class.  This combines only the exact ambient Jacobian
with the already-certified DCT kernel. -/
theorem inv_mul_closedProfileSheetTube_evidence_tendsto
    (profile : VPSP.P1UniformlySeparatedCleanFibreClass.UniformlySeparatedSimpleRootProfile) :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ *
      ∫ z in closedProfileSheetTube,
        VPSP.P2ProfileGaussianDensity.profileDensity profile epsilon z ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, profileSheetRescaledLimitDensity profile p ∂volume)) := by
  have hsheet := profileSheetRescaledDensity_integral_tendsto profile
  apply Tendsto.congr' ?_ hsheet
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hepsilon_pos : 0 < epsilon := hepsilon
  rw [closedProfileSheetTube_integral_eq_epsilon_mul_rescaled profile hepsilon_pos]
  field_simp [ne_of_gt hepsilon_pos]

/-- The same sheet limit supplies an eventual lower bound for the *full*
ambient evidence.  This is deliberately one-sided: it is enough to normalize
the isolated and complement remainders, while the matching global upper
asymptotic remains a later selection-law obligation. -/
theorem eventually_fullEvidence_ge_sheet_floor
    (profile : VPSP.P1UniformlySeparatedCleanFibreClass.UniformlySeparatedSimpleRootProfile) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (1 / 2 : ℝ) *
          (∫ p : ℝ × ℝ, profileSheetRescaledLimitDensity profile p ∂volume) * epsilon ≤
        ∫ z : ℝ × ℝ, VPSP.P2ProfileGaussianDensity.profileDensity profile epsilon z ∂volume := by
  let L : ℝ := ∫ p : ℝ × ℝ, profileSheetRescaledLimitDensity profile p ∂volume
  have hL : 0 < L := by
    exact profileSheetRescaledLimitDensity_integral_pos profile
  have hlimit := inv_mul_closedProfileSheetTube_evidence_tendsto profile
  have hnear := (Metric.tendsto_nhds.mp hlimit) (L / 2) (by linarith : 0 < L / 2)
  filter_upwards [hnear, self_mem_nhdsWithin] with epsilon hdistance hepsilon
  have hepsilon_pos : 0 < epsilon := hepsilon
  have hscaled : L / 2 ≤ epsilon⁻¹ *
      ∫ z in closedProfileSheetTube,
      VPSP.P2ProfileGaussianDensity.profileDensity profile epsilon z ∂volume := by
    rw [Real.dist_eq] at hdistance
    change |(epsilon⁻¹ * ∫ z in closedProfileSheetTube,
        VPSP.P2ProfileGaussianDensity.profileDensity profile epsilon z ∂volume) - L| < L / 2 at hdistance
    have hlower := (abs_sub_lt_iff.mp hdistance).2
    linarith
  have hclosed : epsilon * (L / 2) ≤
      ∫ z in closedProfileSheetTube,
        VPSP.P2ProfileGaussianDensity.profileDensity profile epsilon z ∂volume := by
    calc
      epsilon * (L / 2) ≤ epsilon *
          (epsilon⁻¹ * ∫ z in closedProfileSheetTube,
            VPSP.P2ProfileGaussianDensity.profileDensity profile epsilon z ∂volume) :=
        mul_le_mul_of_nonneg_left hscaled hepsilon_pos.le
      _ = ∫ z in closedProfileSheetTube,
          VPSP.P2ProfileGaussianDensity.profileDensity profile epsilon z ∂volume := by
        field_simp [ne_of_gt hepsilon_pos]
  have hfull :
      ∫ z in closedProfileSheetTube,
        VPSP.P2ProfileGaussianDensity.profileDensity profile epsilon z ∂volume ≤
      ∫ z : ℝ × ℝ, VPSP.P2ProfileGaussianDensity.profileDensity profile epsilon z ∂volume :=
    setIntegral_le_integral
      (VPSP.P2ProfileGaussianDensity.integrable_profileDensity profile epsilon)
      (Filter.Eventually.of_forall fun z =>
        VPSP.P2ProfileGaussianDensity.profileDensity_nonneg profile epsilon z)
  change (1 / 2 : ℝ) * L * epsilon ≤ _
  calc
    (1 / 2 : ℝ) * L * epsilon = epsilon * (L / 2) := by ring
    _ ≤ _ := hclosed.trans hfull

end

end VPSP.P2ProfileSheetChangeOfVariables

#print axioms VPSP.P2ProfileSheetChangeOfVariables.integralOn_image_sheetRescaling_eq
#print axioms VPSP.P2ProfileSheetChangeOfVariables.closedProfileSheetTube_integral_eq_epsilon_mul_rescaled
#print axioms VPSP.P2ProfileSheetChangeOfVariables.eventually_fullEvidence_ge_sheet_floor
