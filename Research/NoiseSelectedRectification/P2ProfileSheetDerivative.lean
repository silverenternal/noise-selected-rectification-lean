import Research.NoiseSelectedRectification.P1UniformlySeparatedCleanFibreClass
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Actual sheet derivative for the P2 profile calibration

The profile energy identity alone does not identify the normal Gram factor.
This module calculates the Fréchet derivative of the literal two-output
residual on its noncompact sheet.  It is a concrete P2-G1 calibration, not a
variable-rank normal-bundle or coarea theorem.
-/

namespace VPSP.P2ProfileSheetDerivative

open VPSP.P1UniformlySeparatedCleanFibreClass
open VPSP.P1UniformlySeparatedCleanFibreClass.UniformlySeparatedSimpleRootProfile

noncomputable section

/-- The actual derivative of the profile residual at `(s,0)`. -/
def profileSheetDerivative (profile : UniformlySeparatedSimpleRootProfile) (s : ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (profile.g s • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The literal profile map has the expected rank-one derivative on the
selected sheet.  The tangential derivative disappears because the vertical
factor vanishes on that sheet. -/
theorem hasFDerivAt_profile_forward_on_sheet
    (profile : UniformlySeparatedSimpleRootProfile) (s : ℝ) :
    HasFDerivAt profile.forward (profileSheetDerivative profile s) (s, 0) := by
  let z : ℝ × ℝ := (s, 0)
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hg : HasFDerivAt profile.g (fderiv ℝ profile.g s) s :=
    ((profile.contDiff_three.differentiable (by norm_num)) s).hasFDerivAt
  have hgf : HasFDerivAt (fun p : ℝ × ℝ => profile.g p.1)
      ((fderiv ℝ profile.g s).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) z := by
    convert hg.comp z hfst using 1 <;> try rfl
  have hfirst := hsnd.mul hgf
  have hsecond := hsnd.mul (hsnd.sub_const 1)
  have hpair := hfirst.prodMk hsecond
  unfold UniformlySeparatedSimpleRootProfile.forward profileSheetDerivative
  change HasFDerivAt (fun p : ℝ × ℝ =>
      (p.2 * profile.g p.1, p.2 * (p.2 - 1)))
    ((profile.g s • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, 0)
  convert hpair using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro w
  ext <;> simp [z]

theorem fderiv_profile_forward_on_sheet
    (profile : UniformlySeparatedSimpleRootProfile) (s : ℝ) :
    fderiv ℝ profile.forward (s, 0) = profileSheetDerivative profile s :=
  (hasFDerivAt_profile_forward_on_sheet profile s).fderiv

/-- Restricting the actual derivative to the vertical normal direction gives
the vector `(g(s),-1)` which supplies the profile Gram scale. -/
theorem profileSheetDerivative_apply_vertical
    (profile : UniformlySeparatedSimpleRootProfile) (s h : ℝ) :
    profileSheetDerivative profile s (0, h) = h • (profile.g s, -1) := by
  ext <;> simp [profileSheetDerivative, smul_eq_mul]
  ring

/-- The square of the Euclidean length of the normal derivative vector is
exactly `1 + g(s)^2`; this is the profile instance of the normal Gram square.
The statement uses coordinates deliberately, because Lean's product norm is
not the Euclidean norm used by the posterior geometry. -/
theorem profileSheetNormalGramSquare
    (profile : UniformlySeparatedSimpleRootProfile) (s : ℝ) :
    profile.g s ^ 2 + (-1 : ℝ) ^ 2 = 1 + profile.g s ^ 2 := by
  ring

/-- The actual derivative at an isolated root.  Unlike the sheet derivative,
both ambient directions survive here. -/
def profileIsolatedDerivative (profile : UniformlySeparatedSimpleRootProfile) (r : ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((fderiv ℝ profile.g r).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- At a literal root on the upper fibre, the profile residual has the
rank-two derivative with diagonal normal coordinates `(g'(r),1)`. -/
theorem hasFDerivAt_profile_forward_on_isolatedRoot
    (profile : UniformlySeparatedSimpleRootProfile) {r : ℝ}
    (hr : r ∈ profile.roots) :
    HasFDerivAt profile.forward (profileIsolatedDerivative profile r) (r, 1) := by
  let z : ℝ × ℝ := (r, 1)
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hroot : profile.g r = 0 := (profile.root_iff r).mpr hr
  have hg : HasFDerivAt profile.g (fderiv ℝ profile.g r) r :=
    ((profile.contDiff_three.differentiable (by norm_num)) r).hasFDerivAt
  have hgf : HasFDerivAt (fun p : ℝ × ℝ => profile.g p.1)
      ((fderiv ℝ profile.g r).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) z := by
    convert hg.comp z hfst using 1 <;> try rfl
  have hfirst := hsnd.mul hgf
  have hsecond := hsnd.mul (hsnd.sub_const 1)
  have hpair := hfirst.prodMk hsecond
  unfold UniformlySeparatedSimpleRootProfile.forward profileIsolatedDerivative
  change HasFDerivAt (fun p : ℝ × ℝ =>
      (p.2 * profile.g p.1, p.2 * (p.2 - 1)))
    (((fderiv ℝ profile.g r).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) (r, 1)
  convert hpair using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro w
  ext <;> simp [z, hroot]

theorem fderiv_profile_forward_on_isolatedRoot
    (profile : UniformlySeparatedSimpleRootProfile) {r : ℝ}
    (hr : r ∈ profile.roots) :
    fderiv ℝ profile.forward (r, 1) = profileIsolatedDerivative profile r :=
  (hasFDerivAt_profile_forward_on_isolatedRoot profile hr).fderiv

/-- The isolated derivative is surjective exactly under the literal scalar
root regularity condition.  This is the rank-two branch of the profile's
mixed-codimension geometry. -/
theorem profileIsolatedDerivative_surjective_of_regular
    (profile : UniformlySeparatedSimpleRootProfile) (r : ℝ)
    (hregular : deriv profile.g r ≠ 0) :
    Function.Surjective (profileIsolatedDerivative profile r) := by
  intro q
  refine ⟨(q.1 / deriv profile.g r, q.2), ?_⟩
  ext
  · simp [profileIsolatedDerivative, fderiv_eq_smul_deriv, hregular]
  · simp [profileIsolatedDerivative]

theorem fderiv_profile_forward_on_isolatedRoot_surjective_of_regular
    (profile : UniformlySeparatedSimpleRootProfile) {r : ℝ}
    (hr : r ∈ profile.roots) (hregular : deriv profile.g r ≠ 0) :
    Function.Surjective (fderiv ℝ profile.forward (r, 1)) := by
  rw [fderiv_profile_forward_on_isolatedRoot profile hr]
  exact profileIsolatedDerivative_surjective_of_regular profile r hregular

end

end VPSP.P2ProfileSheetDerivative

#print axioms VPSP.P2ProfileSheetDerivative.hasFDerivAt_profile_forward_on_sheet
#print axioms VPSP.P2ProfileSheetDerivative.fderiv_profile_forward_on_sheet
#print axioms VPSP.P2ProfileSheetDerivative.profileSheetDerivative_apply_vertical
#print axioms VPSP.P2ProfileSheetDerivative.hasFDerivAt_profile_forward_on_isolatedRoot
#print axioms VPSP.P2ProfileSheetDerivative.fderiv_profile_forward_on_isolatedRoot_surjective_of_regular
