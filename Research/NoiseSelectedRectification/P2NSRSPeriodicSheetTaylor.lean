import Research.NoiseSelectedRectification.P2NSRSPeriodicSheetDerivative
import Research.NoiseSelectedRectification.P2NSRSPeriodicTaylorCertificate

/-!
# Literal closed-grid Taylor certificate on the periodic sheet

The periodic sheet cannot inherit the isolated-root certificate: its
codimension is one and its base coordinate is noncompact.  This file derives
one uniform certificate from the literal residual, then feeds it into the
same least closed-grid selector used by the promoted NSR-S integrand.
-/

namespace VPSP.P2NSRSPeriodicSheetTaylor

open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSDerivedLocalGeometry
open VPSP.P2NSRSPeriodicSheetDerivative
open VPSP.P2NSRSPeriodicTaylorCertificate

noncomputable section

/-- The Euclidean NSR-S Taylor error on the literal sheet is exactly the
transport of the raw two-coordinate error. -/
theorem periodicPlane_sheetTaylorError_eq_transport_raw (s u v : ℝ) :
    periodicPlaneForward
        (pairToPlane (periodicSheetPoint s) + pairToPlane (u, v)) -
        periodicPlaneForward (pairToPlane (periodicSheetPoint s)) -
        fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s))
          (pairToPlane (u, v)) =
      pairToPlane
        (periodicMixedForward (s + u, v) -
          periodicMixedForward (periodicSheetPoint s) -
          periodicMixedForwardDerivative (periodicSheetPoint s) (u, v)) := by
  rw [fderiv_periodicPlaneForward]
  simp only [periodicPlaneForward, planeToPair_add, planeToPair_pairToPlane,
    ContinuousLinearMap.comp_apply, planeToPairLinear_apply, pairToPlaneLinear_apply]
  rw [← pairToPlane_sub, ← pairToPlane_sub]
  congr 1
  congr 1
  apply Prod.ext
  · simp [periodicSheetPoint]
  · simp [periodicSheetPoint]

/-- Exact first-order raw sheet residual.  Unlike the isolated branch, the
only first component error is the change of sine along the sheet; it is
therefore globally Lipschitz in the tangential increment. -/
theorem periodicMixed_sheetTaylorError_normal_form (s u v : ℝ) :
    periodicMixedForward (s + u, v) -
        periodicMixedForward (periodicSheetPoint s) -
        periodicMixedForwardDerivative (periodicSheetPoint s) (u, v) =
      (v * (Real.sin (Real.pi * (s + u)) - Real.sin (Real.pi * s)), v ^ 2) := by
  rw [periodicMixedForward_sheetPoint, periodicMixedForwardDerivative_on_sheet]
  apply Prod.ext <;> simp [periodicMixedForward, smul_eq_mul] <;> ring

/-- The sheet sine variation is uniformly quadratic after multiplication by
the normal increment.  No compactness or periodic selector assumption is
used: this is the global Lipschitz inequality for `sin` plus `π≤4`. -/
theorem abs_periodicMixed_sheetTaylorError_fst_le_quadratic (s u v : ℝ) :
    |v * (Real.sin (Real.pi * (s + u)) - Real.sin (Real.pi * s))| ≤
      2 * (u ^ 2 + v ^ 2) := by
  have hsin : |Real.sin (Real.pi * (s + u)) - Real.sin (Real.pi * s)| ≤
      |Real.pi * (s + u) - Real.pi * s| :=
    Real.abs_sin_sub_sin_le _ _
  have hphase : Real.pi * (s + u) - Real.pi * s = Real.pi * u := by ring
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have hpipos : 0 ≤ Real.pi := Real.pi_pos.le
  have hpiu : |Real.pi * u| ≤ 4 * |u| := by
    rw [abs_mul, abs_of_nonneg hpipos]
    gcongr
  have htwice : 2 * |u| * |v| ≤ u ^ 2 + v ^ 2 := by
    rw [← sq_abs u, ← sq_abs v]
    nlinarith [sq_nonneg (|u| - |v|)]
  rw [abs_mul]
  calc
    |v| * |Real.sin (Real.pi * (s + u)) - Real.sin (Real.pi * s)| ≤
        |v| * |Real.pi * (s + u) - Real.pi * s| :=
      mul_le_mul_of_nonneg_left hsin (abs_nonneg _)
    _ = |v| * |Real.pi * u| := by rw [hphase]
    _ ≤ |v| * (4 * |u|) :=
      mul_le_mul_of_nonneg_left hpiu (abs_nonneg _)
    _ = 2 * (2 * |u| * |v|) := by ring
    _ ≤ 2 * (u ^ 2 + v ^ 2) := mul_le_mul_of_nonneg_left htwice (by norm_num)

/-- A uniform product-norm quadratic bound for the actual raw sheet
remainder.  The second coordinate is the genuine normal quadratic term. -/
theorem norm_periodicMixed_sheetTaylorError_le_quadratic (s u v : ℝ) :
    ‖periodicMixedForward (s + u, v) -
        periodicMixedForward (periodicSheetPoint s) -
        periodicMixedForwardDerivative (periodicSheetPoint s) (u, v)‖ ≤
      2 * (u ^ 2 + v ^ 2) := by
  rw [periodicMixed_sheetTaylorError_normal_form, Prod.norm_mk]
  apply max_le
  · simpa [Real.norm_eq_abs] using abs_periodicMixed_sheetTaylorError_fst_le_quadratic s u v
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg v)]
    nlinarith [sq_nonneg u, sq_nonneg v]

/-- Transport the raw uniform estimate to the literal Euclidean NSR-S
ambient, retaining the explicit `sqrt(2)` norm cost. -/
theorem norm_periodicPlane_sheetTaylorError_le_quadratic (s u v : ℝ) :
    ‖periodicPlaneForward
        (pairToPlane (periodicSheetPoint s) + pairToPlane (u, v)) -
        periodicPlaneForward (pairToPlane (periodicSheetPoint s)) -
        fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s))
          (pairToPlane (u, v))‖ ≤
      (2 * Real.sqrt 2) * (u ^ 2 + v ^ 2) := by
  rw [periodicPlane_sheetTaylorError_eq_transport_raw]
  calc
    ‖pairToPlane
        (periodicMixedForward (s + u, v) -
          periodicMixedForward (periodicSheetPoint s) -
          periodicMixedForwardDerivative (periodicSheetPoint s) (u, v))‖ ≤
        Real.sqrt 2 * ‖periodicMixedForward (s + u, v) -
          periodicMixedForward (periodicSheetPoint s) -
          periodicMixedForwardDerivative (periodicSheetPoint s) (u, v)‖ :=
      norm_pairToPlane_le_sqrt_two_prod_norm _
    _ ≤ Real.sqrt 2 * (2 * (u ^ 2 + v ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (norm_periodicMixed_sheetTaylorError_le_quadratic s u v)
        (Real.sqrt_nonneg _)
    _ = (2 * Real.sqrt 2) * (u ^ 2 + v ^ 2) := by ring

/-- Coordinate-free Euclidean form of the uniform sheet remainder bound. -/
theorem norm_periodicPlane_sheetTaylorError_le_quadratic_plane
    (s : ℝ) (d : Plane) :
    ‖periodicPlaneForward (pairToPlane (periodicSheetPoint s) + d) -
        periodicPlaneForward (pairToPlane (periodicSheetPoint s)) -
        fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s)) d‖ ≤
      (4 * Real.sqrt 2) * ‖d‖ ^ 2 := by
  let u : ℝ := (planeToPair d).1
  let v : ℝ := (planeToPair d).2
  have hd_pair : pairToPlane (u, v) = d := by
    simpa [u, v] using pairToPlane_planeToPair d
  have hu_sq : u ^ 2 ≤ ‖d‖ ^ 2 := by
    have h := abs_planeToPair_fst_le_norm d
    simpa [u, sq_abs] using (sq_le_sq₀ (abs_nonneg u) (norm_nonneg d)).mpr h
  have hv_sq : v ^ 2 ≤ ‖d‖ ^ 2 := by
    have h := abs_planeToPair_snd_le_norm d
    simpa [v, sq_abs] using (sq_le_sq₀ (abs_nonneg v) (norm_nonneg d)).mpr h
  have huv_sq : u ^ 2 + v ^ 2 ≤ 2 * ‖d‖ ^ 2 := by linarith
  calc
    ‖periodicPlaneForward (pairToPlane (periodicSheetPoint s) + d) -
        periodicPlaneForward (pairToPlane (periodicSheetPoint s)) -
        fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s)) d‖ =
      ‖periodicPlaneForward (pairToPlane (periodicSheetPoint s) + pairToPlane (u, v)) -
        periodicPlaneForward (pairToPlane (periodicSheetPoint s)) -
        fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s))
          (pairToPlane (u, v))‖ := by rw [hd_pair]
    _ ≤ (2 * Real.sqrt 2) * (u ^ 2 + v ^ 2) :=
      norm_periodicPlane_sheetTaylorError_le_quadratic s u v
    _ ≤ (2 * Real.sqrt 2) * (2 * ‖d‖ ^ 2) :=
      mul_le_mul_of_nonneg_left huv_sq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    _ = (4 * Real.sqrt 2) * ‖d‖ ^ 2 := by ring

/-- One uniform closed-grid certificate works at every literal sheet point.
The certificate is for the same canonical selector as the root proof, so no
parallel radius is introduced. -/
theorem periodicSheet_closedGridCertificate (s : ℝ) :
    IsClosedIntegerTaylorCertificate periodicNSRSSkeleton
      (pairToPlane (periodicSheetPoint s)) 16 := by
  intro w hw
  let r : ℝ := ((16 + 1 : ℕ) : ℝ)⁻¹
  let d : Plane := r • w
  have hr_nonneg : 0 ≤ r := by dsimp [r]; positivity
  have hd_norm : ‖d‖ ≤ 1 := by
    dsimp [d]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr_nonneg]
    have hw' : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    calc
      r * ‖w‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hw' hr_nonneg
      _ ≤ 1 := by norm_num [r]
  have hbound := norm_periodicPlane_sheetTaylorError_le_quadratic_plane s d
  simp only [residualTaylorError, NSRSFibreSkeleton.residual, periodicNSRSSkeleton]
  have hcancel (a b t : Plane) : a - t - (b - t) = a - b := by abel
  rw [hcancel]
  simp only [add_sub_cancel_left]
  change ‖periodicPlaneForward (pairToPlane (periodicSheetPoint s) + r • w) -
      periodicPlaneForward (pairToPlane (periodicSheetPoint s)) -
      fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s)) (r • w)‖ ≤
    (16 + 1 : ℝ) * ‖r • w‖ ^ 2
  have hbound' : ‖periodicPlaneForward (pairToPlane (periodicSheetPoint s) + r • w) -
      periodicPlaneForward (pairToPlane (periodicSheetPoint s)) -
      fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s)) (r • w)‖ ≤
      (4 * Real.sqrt 2) * ‖r • w‖ ^ 2 := by
    simpa [d] using hbound
  calc
    ‖periodicPlaneForward (pairToPlane (periodicSheetPoint s) + r • w) -
        periodicPlaneForward (pairToPlane (periodicSheetPoint s)) -
        fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s)) (r • w)‖ ≤
      (4 * Real.sqrt 2) * ‖r • w‖ ^ 2 := hbound'
    _ ≤ (16 + 1 : ℝ) * ‖r • w‖ ^ 2 := by
      have hsqrt_le_two : Real.sqrt 2 ≤ 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [sq_nonneg (‖r • w‖)]

/-- The promoted least closed-grid index is uniformly bounded on the true
noncompact sheet. -/
theorem periodicSheet_canonicalTaylorIndex_le_16 (s : ℝ) :
    canonicalClosedTaylorCertificateIndex periodicNSRSSkeleton
      (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
        contDiff_periodicPlaneForward)
      (pairToPlane (periodicSheetPoint s)) ≤ 16 :=
  canonicalClosedTaylorCertificateIndex_le_of_certificate periodicNSRSSkeleton
    (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
      contDiff_periodicPlaneForward)
    (pairToPlane (periodicSheetPoint s)) 16
    (periodicSheet_closedGridCertificate s)

theorem periodicSheet_canonicalTaylorRemainder_le_17 (s : ℝ) :
    canonicalClosedTaylorRemainder periodicNSRSSkeleton
      (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
        contDiff_periodicPlaneForward)
      (pairToPlane (periodicSheetPoint s)) ≤ 17 := by
  convert canonicalClosedTaylorRemainder_le_of_certificate periodicNSRSSkeleton
    (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
      contDiff_periodicPlaneForward)
    (pairToPlane (periodicSheetPoint s)) 16
    (periodicSheet_closedGridCertificate s) using 1
  all_goals norm_num

theorem periodicSheet_canonicalTaylorWindow_ge_inv_17 (s : ℝ) :
    ((17 : ℝ)⁻¹) ≤ canonicalClosedTaylorWindow periodicNSRSSkeleton
      (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
        contDiff_periodicPlaneForward)
      (pairToPlane (periodicSheetPoint s)) := by
  convert canonicalClosedTaylorWindow_least_lower_bound_of_certificate periodicNSRSSkeleton
    (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
      contDiff_periodicPlaneForward)
    (pairToPlane (periodicSheetPoint s)) 16
    (periodicSheet_closedGridCertificate s) using 1
  all_goals norm_num

end

end VPSP.P2NSRSPeriodicSheetTaylor

#print axioms VPSP.P2NSRSPeriodicSheetTaylor.periodicPlane_sheetTaylorError_eq_transport_raw
#print axioms VPSP.P2NSRSPeriodicSheetTaylor.periodicMixed_sheetTaylorError_normal_form
#print axioms VPSP.P2NSRSPeriodicSheetTaylor.abs_periodicMixed_sheetTaylorError_fst_le_quadratic
#print axioms VPSP.P2NSRSPeriodicSheetTaylor.norm_periodicMixed_sheetTaylorError_le_quadratic
#print axioms VPSP.P2NSRSPeriodicSheetTaylor.norm_periodicPlane_sheetTaylorError_le_quadratic
#print axioms VPSP.P2NSRSPeriodicSheetTaylor.norm_periodicPlane_sheetTaylorError_le_quadratic_plane
#print axioms VPSP.P2NSRSPeriodicSheetTaylor.periodicSheet_closedGridCertificate
#print axioms VPSP.P2NSRSPeriodicSheetTaylor.periodicSheet_canonicalTaylorIndex_le_16
#print axioms VPSP.P2NSRSPeriodicSheetTaylor.periodicSheet_canonicalTaylorRemainder_le_17
#print axioms VPSP.P2NSRSPeriodicSheetTaylor.periodicSheet_canonicalTaylorWindow_ge_inv_17
