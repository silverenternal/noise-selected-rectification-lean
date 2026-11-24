import Research.NoiseSelectedRectification.P1UniformlySeparatedCleanFibreClass
import Mathlib.Analysis.Calculus.Deriv.Slope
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

open Filter Topology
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

/-- The profile's literal finite-radius coercivity already forces a nonzero
scalar derivative at every root.  This closes the local regularity premise
used by the isolated rank-two derivative, rather than leaving it as a verbal
consequence of the profile definition. -/
theorem deriv_profile_ne_zero_of_uniform_coercivity
    (profile : UniformlySeparatedSimpleRootProfile) {r : ℝ}
    (hr : r ∈ profile.roots) :
    deriv profile.g r ≠ 0 := by
  rcases profile.exists_uniform_physical_geometry with
    ⟨separation, c, rho, eta, hseparation, hc, hrho, hrho_separation,
      hrho_quarter, heta, hseparated, hcoercive, hgap⟩
  intro hzero
  have hroot : profile.g r = 0 := (profile.root_iff r).mpr hr
  have hderiv : HasDerivAt profile.g 0 r := by
    simpa [hzero] using
      ((profile.contDiff_three.differentiable (by norm_num)) r).hasDerivAt
  have htend := hderiv.tendsto_slope_zero
  have hevent : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      |t⁻¹ * (profile.g (r + t) - profile.g r)| < c / 2 := by
    have hhalf : 0 < c / 2 := by linarith
    simpa [smul_eq_mul] using (Metric.tendsto_nhds.mp htend (c / 2) hhalf)
  rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hevent with ⟨u, hu, husub⟩
  rcases Metric.mem_nhds_iff.mp hu with ⟨delta, hdelta, hball⟩
  let t : ℝ := min (delta / 2) (rho / 2)
  have htpos : 0 < t := by
    dsimp [t]
    exact lt_min (by linarith) (by linarith)
  have htne : t ≠ 0 := ne_of_gt htpos
  have htdelta : dist t 0 < delta := by
    calc
      dist t 0 = |t| := by rw [Real.dist_eq, sub_zero]
      _ = t := abs_of_pos htpos
      _ ≤ delta / 2 := by
        dsimp [t]
        exact min_le_left _ _
      _ < delta := by linarith
  have htrho : |t| ≤ rho := by
    rw [abs_of_pos htpos]
    dsimp [t]
    exact le_trans (min_le_right _ _) (by linarith)
  have hsmall := husub ⟨hball htdelta, htne⟩
  change |t⁻¹ * (profile.g (r + t) - profile.g r)| < c / 2 at hsmall
  have hcoerce : c * |t| ≤ |profile.g (r + t)| := hcoercive hr htrho
  have hinv_nonneg : 0 ≤ t⁻¹ := (inv_nonneg.mpr htpos.le)
  have hlower : c ≤ |t⁻¹ * (profile.g (r + t) - profile.g r)| := by
    calc
      c = t⁻¹ * (c * |t|) := by
        rw [abs_of_pos htpos]
        field_simp [htne]
      _ ≤ t⁻¹ * |profile.g (r + t)| :=
        mul_le_mul_of_nonneg_left hcoerce hinv_nonneg
      _ = |t⁻¹ * (profile.g (r + t) - profile.g r)| := by
        rw [hroot]
        simp [abs_mul, abs_of_pos htpos]
  linarith [hsmall, hlower]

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

/-- Consequently every literal isolated root of the profile has a surjective
two-dimensional derivative derived entirely from the stored F-side geometry. -/
theorem fderiv_profile_forward_on_isolatedRoot_surjective
    (profile : UniformlySeparatedSimpleRootProfile) {r : ℝ}
    (hr : r ∈ profile.roots) :
    Function.Surjective (fderiv ℝ profile.forward (r, 1)) :=
  fderiv_profile_forward_on_isolatedRoot_surjective_of_regular profile hr
    (deriv_profile_ne_zero_of_uniform_coercivity profile hr)

end

end VPSP.P2ProfileSheetDerivative

#print axioms VPSP.P2ProfileSheetDerivative.hasFDerivAt_profile_forward_on_sheet
#print axioms VPSP.P2ProfileSheetDerivative.fderiv_profile_forward_on_sheet
#print axioms VPSP.P2ProfileSheetDerivative.profileSheetDerivative_apply_vertical
#print axioms VPSP.P2ProfileSheetDerivative.hasFDerivAt_profile_forward_on_isolatedRoot
#print axioms VPSP.P2ProfileSheetDerivative.deriv_profile_ne_zero_of_uniform_coercivity
#print axioms VPSP.P2ProfileSheetDerivative.fderiv_profile_forward_on_isolatedRoot_surjective_of_regular
#print axioms VPSP.P2ProfileSheetDerivative.fderiv_profile_forward_on_isolatedRoot_surjective
