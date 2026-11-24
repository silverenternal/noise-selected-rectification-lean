import Research.NoiseSelectedRectification.P1TwoVariableTubeJacobian
import Research.NoiseSelectedRectification.P2ProfileGaussianDensity

/-!
# Exact physical change of variables for profile isolated tubes

The root-specific rescaling is an affine bijection of the ambient plane.  This
module certifies its derivative, determinant and local set-integral formula.
The factor is exactly `epsilon^2`; it is not absorbed into a branch density or
an asymptotic notation.
-/

namespace VPSP.P2ProfileIsolatedChangeOfVariables

open MeasureTheory Set
open VPSP.P1TwoVariableTubeJacobian
open VPSP.P1UniformlySeparatedCleanFibreClass
open VPSP.P1UniformlySeparatedCleanFibreClass.UniformlySeparatedSimpleRootProfile
open VPSP.P2ProfileIsolatedRescaling

noncomputable section

/-- The constant derivative of the literal root-centred isotropic rescaling. -/
def isolatedRescalingDerivative (epsilon : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![epsilon, 0; 0, epsilon]).toContinuousLinearMap

theorem hasFDerivAt_isolatedRescaling (r epsilon : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => isolatedRescaling r epsilon q.1 q.2)
      (isolatedRescalingDerivative epsilon) p := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hfirst : HasFDerivAt (fun q : ℝ × ℝ => r + epsilon * q.1)
      (epsilon • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    simpa [smul_eq_mul] using (hfst.const_mul epsilon).const_add r
  have hsecond : HasFDerivAt (fun q : ℝ × ℝ => 1 + epsilon * q.2)
      (epsilon • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa [smul_eq_mul] using (hsnd.const_mul epsilon).const_add 1
  unfold isolatedRescaling isolatedTubeCoordinate isolatedRescalingDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert HasFDerivAt.prodMk hfirst hsecond using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro w
  apply Prod.ext <;> simp [smul_eq_mul]

theorem isolatedRescalingDerivative_det (epsilon : ℝ) :
    (isolatedRescalingDerivative epsilon).det = epsilon ^ 2 := by
  unfold isolatedRescalingDerivative
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

theorem isolatedRescaling_bijective (r : ℝ) {epsilon : ℝ} (hepsilon : epsilon ≠ 0) :
    Function.Bijective (fun q : ℝ × ℝ => isolatedRescaling r epsilon q.1 q.2) := by
  constructor
  · intro p q hpq
    have hfst : r + epsilon * p.1 = r + epsilon * q.1 := by
      simpa [isolatedRescaling, isolatedTubeCoordinate] using congrArg Prod.fst hpq
    have hsnd : 1 + epsilon * p.2 = 1 + epsilon * q.2 := by
      simpa [isolatedRescaling, isolatedTubeCoordinate] using congrArg Prod.snd hpq
    apply Prod.ext
    · exact mul_left_cancel₀ hepsilon (by linarith)
    · exact mul_left_cancel₀ hepsilon (by linarith)
  · intro z
    refine ⟨((z.1 - r) / epsilon, (z.2 - 1) / epsilon), ?_⟩
    apply Prod.ext <;> simp [isolatedRescaling, isolatedTubeCoordinate, mul_div_cancel₀ _ hepsilon]

/-- Local ambient-to-rescaled integration with the true two-normal
Jacobian.  The equality is valid for any measurable coordinate set; later
root-tube estimates must separately choose the physical set they own. -/
theorem integralOn_image_isolatedRescaling_eq
    (r : ℝ) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) (f : ℝ × ℝ → ℝ) :
    ∫ x in (fun q : ℝ × ℝ => isolatedRescaling r epsilon q.1 q.2) '' s, f x ∂volume =
      epsilon ^ 2 * ∫ q in s, f (isolatedRescaling r epsilon q.1 q.2) ∂volume := by
  have hchange := integralOn_image_eq_integralOn_abs_det_fderiv_mul
    (fun q : ℝ × ℝ => isolatedRescaling r epsilon q.1 q.2)
    (fun _ => isolatedRescalingDerivative epsilon) s hs
    (fun q _ => (hasFDerivAt_isolatedRescaling r epsilon q).hasFDerivWithinAt)
    (isolatedRescaling_bijective r (ne_of_gt hepsilon)).injective.injOn f
  calc
    ∫ x in (fun q : ℝ × ℝ => isolatedRescaling r epsilon q.1 q.2) '' s, f x ∂volume =
        ∫ q in s, |(isolatedRescalingDerivative epsilon).det| *
          f (isolatedRescaling r epsilon q.1 q.2) ∂volume := hchange
    _ = ∫ q in s, epsilon ^ 2 * f (isolatedRescaling r epsilon q.1 q.2) ∂volume := by
      apply setIntegral_congr_fun hs
      intro q _
      rw [isolatedRescalingDerivative_det, abs_of_nonneg (sq_nonneg _)]
    _ = epsilon ^ 2 * ∫ q in s, f (isolatedRescaling r epsilon q.1 q.2) ∂volume := by
      rw [integral_const_mul]

end

end VPSP.P2ProfileIsolatedChangeOfVariables

#print axioms VPSP.P2ProfileIsolatedChangeOfVariables.hasFDerivAt_isolatedRescaling
#print axioms VPSP.P2ProfileIsolatedChangeOfVariables.integralOn_image_isolatedRescaling_eq
