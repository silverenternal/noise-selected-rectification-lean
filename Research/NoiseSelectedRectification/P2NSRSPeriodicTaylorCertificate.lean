import Research.NoiseSelectedRectification.P2NSRSPositiveWitnessOwnership
import Research.NoiseSelectedRectification.P2NSRSClosedGridTaylor

/-!
# Exact periodic root Taylor remainder

The closed-grid selector can only be controlled by an explicit certificate
for its *literal* Taylor error.  This file starts that calculation in the raw
periodic coordinates, where the remainder has an exact normal form.  The
Euclidean transport and the selector comparison are intentionally deferred to
the next node, so no product-norm estimate is silently promoted to the NSR-S
ambient.
-/

namespace VPSP.P2NSRSPeriodicTaylorCertificate

open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSDerivedLocalGeometry

noncomputable section

/-- The explicit coordinate transport preserves addition as the bundled
linear map does.  Naming this identity keeps the upcoming Taylor transport
from relying on an implicit product/Euclidean identification. -/
theorem planeToPair_add (x y : Plane) :
    planeToPair (x + y) = planeToPair x + planeToPair y := by
  rw [← planeToPairLinear_apply, map_add, planeToPairLinear_apply, planeToPairLinear_apply]

theorem pairToPlane_add (x y : ℝ × ℝ) :
    pairToPlane (x + y) = pairToPlane x + pairToPlane y := by
  rw [← pairToPlaneLinear_apply, map_add, pairToPlaneLinear_apply, pairToPlaneLinear_apply]

theorem pairToPlane_sub (x y : ℝ × ℝ) :
    pairToPlane (x - y) = pairToPlane x - pairToPlane y := by
  rw [← pairToPlaneLinear_apply, map_sub, pairToPlaneLinear_apply, pairToPlaneLinear_apply]

/-- The Euclidean NSR-S Taylor error at an isolated branch is exactly the
linear transport of the raw error.  This connects the explicit source-side
calculation to the actual `fderiv` used by the promoted selector. -/
theorem periodicPlane_isolatedTaylorError_eq_transport_raw (n : ℤ) (u v : ℝ) :
    periodicPlaneForward
        (pairToPlane (periodicIsolatedPoint n) + pairToPlane (u, v)) -
        periodicPlaneForward (pairToPlane (periodicIsolatedPoint n)) -
        fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint n))
          (pairToPlane (u, v)) =
      pairToPlane
        (periodicMixedForward (periodicIsolatedTubeCoordinate n (u, v)) -
          periodicMixedForward (periodicIsolatedPoint n) -
          periodicMixedForwardDerivative (periodicIsolatedPoint n) (u, v)) := by
  rw [fderiv_periodicPlaneForward]
  simp only [periodicPlaneForward, planeToPair_add, planeToPair_pairToPlane,
    ContinuousLinearMap.comp_apply, planeToPairLinear_apply, pairToPlaneLinear_apply]
  rw [← pairToPlane_sub, ← pairToPlane_sub]
  congr 1

/-- Exact first-order Taylor residual at the `n`-th isolated root.  The first
component records both the sine remainder and the mixed `v sin(pi u)` term;
the second is precisely the quadratic `v^2` remainder. -/
theorem periodicMixed_isolatedTaylorError_normal_form (n : ℤ) (u v : ℝ) :
    periodicMixedForward (periodicIsolatedTubeCoordinate n (u, v)) -
        periodicMixedForward (periodicIsolatedPoint n) -
        periodicMixedForwardDerivative (periodicIsolatedPoint n) (u, v) =
      ((1 + v) * ((-1 : ℝ) ^ n) * Real.sin (Real.pi * u) -
          Real.pi * ((-1 : ℝ) ^ n) * u,
        v ^ 2) := by
  rw [periodicMixedForward_isolated_normal_form,
    periodicMixedForward_isolatedPoint,
    periodicMixedForwardDerivative_at_isolatedPoint]
  apply Prod.ext <;> simp
  all_goals ring

/-- The scalar sine defect which appears in the first component is genuinely
third order.  This is the analytic input needed to make the mixed root
remainder uniformly quadratic after restricting to a unit neighbourhood. -/
theorem abs_pi_mul_sub_sin_le_cubic (u : ℝ) :
    |Real.pi * u - Real.sin (Real.pi * u)| ≤ |Real.pi * u| ^ 3 / 6 := by
  simpa [abs_sub_comm] using Real.abs_sub_sin_le (Real.pi * u)

/-- The first raw Taylor component is controlled by a third-order sine
defect plus the genuinely quadratic mixed term.  This is an exact analytic
bound, prior to any norm transport into the Euclidean NSR-S ambient. -/
theorem abs_periodicMixed_isolatedTaylorError_fst_le (n : ℤ) (u v : ℝ) :
    |(1 + v) * ((-1 : ℝ) ^ n) * Real.sin (Real.pi * u) -
        Real.pi * ((-1 : ℝ) ^ n) * u| ≤
      |Real.pi * u| ^ 3 / 6 + |v| * |Real.pi * u| := by
  have hsign : |((-1 : ℝ) ^ n)| = 1 := by
    rw [abs_zpow]
    norm_num
  rw [show (1 + v) * ((-1 : ℝ) ^ n) * Real.sin (Real.pi * u) -
      Real.pi * ((-1 : ℝ) ^ n) * u =
      ((-1 : ℝ) ^ n) * ((Real.sin (Real.pi * u) - Real.pi * u) +
        v * Real.sin (Real.pi * u)) by ring]
  rw [abs_mul, hsign, one_mul]
  calc
      |(Real.sin (Real.pi * u) - Real.pi * u) + v * Real.sin (Real.pi * u)| ≤
      |Real.sin (Real.pi * u) - Real.pi * u| + |v * Real.sin (Real.pi * u)| :=
      abs_add_le _ _
    _ ≤ |Real.pi * u| ^ 3 / 6 + |v| * |Real.pi * u| := by
      gcongr
      · simpa [abs_sub_comm] using abs_pi_mul_sub_sin_le_cubic u
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := Real.pi * u)) (abs_nonneg _)

/-- On the unit horizontal window, the exact first Taylor component has a
root-index-uniform quadratic bound.  The deliberately round constant `16`
is obtained from the library sine remainder bound and `pi <= 4`; no
asymptotic-O notation hides the coefficient. -/
theorem abs_periodicMixed_isolatedTaylorError_fst_le_quadratic
    (n : ℤ) {u v : ℝ} (hu : |u| ≤ 1) :
    |(1 + v) * ((-1 : ℝ) ^ n) * Real.sin (Real.pi * u) -
        Real.pi * ((-1 : ℝ) ^ n) * u| ≤ 16 * (u ^ 2 + v ^ 2) := by
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have hpi_nonneg : 0 ≤ Real.pi := Real.pi_pos.le
  have habs_pi_u : |Real.pi * u| ≤ 4 * |u| := by
    rw [abs_mul, abs_of_nonneg hpi_nonneg]
    gcongr
  have hu_cube : |u| ^ 3 ≤ |u| ^ 2 := by
    calc
      |u| ^ 3 = |u| * |u| ^ 2 := by ring
      _ ≤ 1 * |u| ^ 2 := mul_le_mul_of_nonneg_right hu (sq_nonneg _)
      _ = |u| ^ 2 := by ring
  have hcubic : |Real.pi * u| ^ 3 / 6 ≤ 11 * u ^ 2 := by
    have hpow : |Real.pi * u| ^ 3 ≤ (4 * |u|) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) habs_pi_u 3
    have h64 : (4 * |u|) ^ 3 = 64 * |u| ^ 3 := by ring
    calc
      |Real.pi * u| ^ 3 / 6 ≤ (4 * |u|) ^ 3 / 6 := by gcongr
      _ = (64 * |u| ^ 3) / 6 := by rw [h64]
      _ ≤ 11 * u ^ 2 := by
        rw [← sq_abs u]
        nlinarith
  have htwice_abs_mul : 2 * |u| * |v| ≤ u ^ 2 + v ^ 2 := by
    rw [← sq_abs u, ← sq_abs v]
    nlinarith [sq_nonneg (|u| - |v|)]
  have hmixed : |v| * |Real.pi * u| ≤ 2 * (u ^ 2 + v ^ 2) := by
    calc
      |v| * |Real.pi * u| ≤ |v| * (4 * |u|) :=
        mul_le_mul_of_nonneg_left habs_pi_u (abs_nonneg _)
      _ = 2 * (2 * |u| * |v|) := by ring
      _ ≤ 2 * (u ^ 2 + v ^ 2) := mul_le_mul_of_nonneg_left htwice_abs_mul (by norm_num)
  calc
    |(1 + v) * ((-1 : ℝ) ^ n) * Real.sin (Real.pi * u) -
        Real.pi * ((-1 : ℝ) ^ n) * u| ≤
      |Real.pi * u| ^ 3 / 6 + |v| * |Real.pi * u| :=
      abs_periodicMixed_isolatedTaylorError_fst_le n u v
    _ ≤ 11 * u ^ 2 + 2 * (u ^ 2 + v ^ 2) := add_le_add hcubic hmixed
    _ ≤ 16 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg u, sq_nonneg v]

/-- The full raw two-component Taylor error obeys one explicit, uniform
quadratic estimate on the unit horizontal window.  This is the source-side
certificate that will be transported before it is admitted to the canonical
NSR-S closed-grid selector. -/
theorem norm_periodicMixed_isolatedTaylorError_le_quadratic
    (n : ℤ) {u v : ℝ} (hu : |u| ≤ 1) :
    ‖periodicMixedForward (periodicIsolatedTubeCoordinate n (u, v)) -
        periodicMixedForward (periodicIsolatedPoint n) -
        periodicMixedForwardDerivative (periodicIsolatedPoint n) (u, v)‖ ≤
      16 * (u ^ 2 + v ^ 2) := by
  rw [periodicMixed_isolatedTaylorError_normal_form, Prod.norm_mk]
  apply max_le
  · simpa [Real.norm_eq_abs] using
      abs_periodicMixed_isolatedTaylorError_fst_le_quadratic n hu
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg v)]
    nlinarith [sq_nonneg u, sq_nonneg v]

/-- The raw certificate has now been transported to the actual Euclidean
NSR-S forward map.  The only norm cost is the already-checked explicit
product-to-plane comparison `sqrt(2)`; it is not an unrecorded isometry
assumption. -/
theorem norm_periodicPlane_isolatedTaylorError_le_quadratic
    (n : ℤ) {u v : ℝ} (hu : |u| ≤ 1) :
    ‖periodicPlaneForward
        (pairToPlane (periodicIsolatedPoint n) + pairToPlane (u, v)) -
        periodicPlaneForward (pairToPlane (periodicIsolatedPoint n)) -
        fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint n))
          (pairToPlane (u, v))‖ ≤
      (16 * Real.sqrt 2) * (u ^ 2 + v ^ 2) := by
  rw [periodicPlane_isolatedTaylorError_eq_transport_raw]
  calc
    ‖pairToPlane
        (periodicMixedForward (periodicIsolatedTubeCoordinate n (u, v)) -
          periodicMixedForward (periodicIsolatedPoint n) -
          periodicMixedForwardDerivative (periodicIsolatedPoint n) (u, v))‖ ≤
      Real.sqrt 2 * ‖periodicMixedForward (periodicIsolatedTubeCoordinate n (u, v)) -
        periodicMixedForward (periodicIsolatedPoint n) -
        periodicMixedForwardDerivative (periodicIsolatedPoint n) (u, v)‖ :=
      norm_pairToPlane_le_sqrt_two_prod_norm _
    _ ≤ Real.sqrt 2 * (16 * (u ^ 2 + v ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (norm_periodicMixed_isolatedTaylorError_le_quadratic n hu)
        (Real.sqrt_nonneg _)
    _ = (16 * Real.sqrt 2) * (u ^ 2 + v ^ 2) := by ring

/-- Coordinate-free Euclidean form of the periodic isolated-root remainder
bound.  The conversion uses the actual coordinate transport only to prove a
two-coordinate square estimate, then returns to the literal `Plane` norm. -/
theorem norm_periodicPlane_isolatedTaylorError_le_quadratic_plane
    (n : ℤ) {d : Plane} (hd : ‖d‖ ≤ 1) :
    ‖periodicPlaneForward (pairToPlane (periodicIsolatedPoint n) + d) -
        periodicPlaneForward (pairToPlane (periodicIsolatedPoint n)) -
        fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint n)) d‖ ≤
      (32 * Real.sqrt 2) * ‖d‖ ^ 2 := by
  let u : ℝ := (planeToPair d).1
  let v : ℝ := (planeToPair d).2
  have hd_pair : pairToPlane (u, v) = d := by
    simpa [u, v] using pairToPlane_planeToPair d
  have hu : |u| ≤ 1 := (abs_planeToPair_fst_le_norm d).trans hd
  have hu_sq : u ^ 2 ≤ ‖d‖ ^ 2 := by
    have h := abs_planeToPair_fst_le_norm d
    simpa [u, sq_abs] using (sq_le_sq₀ (abs_nonneg u) (norm_nonneg d)).mpr h
  have hv_sq : v ^ 2 ≤ ‖d‖ ^ 2 := by
    have h := abs_planeToPair_snd_le_norm d
    simpa [v, sq_abs] using (sq_le_sq₀ (abs_nonneg v) (norm_nonneg d)).mpr h
  have huv_sq : u ^ 2 + v ^ 2 ≤ 2 * ‖d‖ ^ 2 := by linarith
  have hsqrt_le_two : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    ‖periodicPlaneForward (pairToPlane (periodicIsolatedPoint n) + d) -
        periodicPlaneForward (pairToPlane (periodicIsolatedPoint n)) -
        fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint n)) d‖ =
      ‖periodicPlaneForward (pairToPlane (periodicIsolatedPoint n) + pairToPlane (u, v)) -
        periodicPlaneForward (pairToPlane (periodicIsolatedPoint n)) -
        fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint n))
          (pairToPlane (u, v))‖ := by rw [hd_pair]
    _ ≤
      (16 * Real.sqrt 2) * (u ^ 2 + v ^ 2) :=
      norm_periodicPlane_isolatedTaylorError_le_quadratic n hu
    _ ≤ (16 * Real.sqrt 2) * (2 * ‖d‖ ^ 2) :=
      mul_le_mul_of_nonneg_left huv_sq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    _ ≤ (32 * Real.sqrt 2) * ‖d‖ ^ 2 := by
      nlinarith [sq_nonneg (‖d‖)]

/-- A single explicit closed-grid certificate (`64`) works at every periodic
isolated root for the literal Euclidean NSR-S residual.  Consequently the
canonical least selector has a uniform, witnessed bound rather than merely
pointwise `C²` existence. -/
theorem periodicIsolated_closedGridCertificate (n : ℤ) :
    IsClosedIntegerTaylorCertificate periodicNSRSSkeleton
      (pairToPlane (periodicIsolatedPoint n)) 64 := by
  intro w hw
  let r : ℝ := ((64 + 1 : ℕ) : ℝ)⁻¹
  let d : Plane := r • w
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    positivity
  have hd_norm : ‖d‖ ≤ 1 := by
    dsimp [d]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr_nonneg]
    have hw' : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    calc
      r * ‖w‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hw' hr_nonneg
      _ ≤ 1 := by norm_num [r]
  have hbound := norm_periodicPlane_isolatedTaylorError_le_quadratic_plane n hd_norm
  have hsqrt_le_two : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [residualTaylorError, NSRSFibreSkeleton.residual, periodicNSRSSkeleton]
  have hcancel (a b t : Plane) : a - t - (b - t) = a - b := by abel
  rw [hcancel]
  simp only [add_sub_cancel_left]
  change ‖periodicPlaneForward (pairToPlane (periodicIsolatedPoint n) + r • w) -
      periodicPlaneForward (pairToPlane (periodicIsolatedPoint n)) -
      fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint n)) (r • w)‖ ≤
    (64 + 1 : ℝ) * ‖r • w‖ ^ 2
  have hbound' : ‖periodicPlaneForward (pairToPlane (periodicIsolatedPoint n) + r • w) -
      periodicPlaneForward (pairToPlane (periodicIsolatedPoint n)) -
      fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint n)) (r • w)‖ ≤
    (32 * Real.sqrt 2) * ‖r • w‖ ^ 2 := by
    simpa [d] using hbound
  calc
    ‖periodicPlaneForward (pairToPlane (periodicIsolatedPoint n) + r • w) -
        periodicPlaneForward (pairToPlane (periodicIsolatedPoint n)) -
        fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint n)) (r • w)‖ ≤
      (32 * Real.sqrt 2) * ‖r • w‖ ^ 2 := hbound'
    _ ≤ (64 + 1 : ℝ) * ‖r • w‖ ^ 2 := by
      nlinarith [sq_nonneg (‖d‖)]

/-- The canonical measurable selector is bounded by the explicit certificate
at every isolated periodic root. -/
theorem periodicIsolated_canonicalTaylorIndex_le_64 (n : ℤ) :
    canonicalClosedTaylorCertificateIndex periodicNSRSSkeleton
      (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
        contDiff_periodicPlaneForward)
      (pairToPlane (periodicIsolatedPoint n)) ≤ 64 :=
  canonicalClosedTaylorCertificateIndex_le_of_certificate periodicNSRSSkeleton
    (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
      contDiff_periodicPlaneForward)
    (pairToPlane (periodicIsolatedPoint n)) 64
    (periodicIsolated_closedGridCertificate n)

theorem periodicIsolated_canonicalTaylorRemainder_le_65 (n : ℤ) :
    canonicalClosedTaylorRemainder periodicNSRSSkeleton
      (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
        contDiff_periodicPlaneForward)
      (pairToPlane (periodicIsolatedPoint n)) ≤ 65 := by
  convert canonicalClosedTaylorRemainder_le_of_certificate periodicNSRSSkeleton
    (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
      contDiff_periodicPlaneForward)
    (pairToPlane (periodicIsolatedPoint n)) 64
    (periodicIsolated_closedGridCertificate n) using 1 <;> norm_num

theorem periodicIsolated_canonicalTaylorWindow_ge_inv_65 (n : ℤ) :
    ((65 : ℝ)⁻¹) ≤ canonicalClosedTaylorWindow periodicNSRSSkeleton
      (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
        contDiff_periodicPlaneForward)
      (pairToPlane (periodicIsolatedPoint n)) := by
  convert canonicalClosedTaylorWindow_least_lower_bound_of_certificate periodicNSRSSkeleton
    (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
      contDiff_periodicPlaneForward)
    (pairToPlane (periodicIsolatedPoint n)) 64
    (periodicIsolated_closedGridCertificate n) using 1 <;> norm_num

end

end VPSP.P2NSRSPeriodicTaylorCertificate

#print axioms VPSP.P2NSRSPeriodicTaylorCertificate.periodicMixed_isolatedTaylorError_normal_form
#print axioms VPSP.P2NSRSPeriodicTaylorCertificate.abs_pi_mul_sub_sin_le_cubic
#print axioms VPSP.P2NSRSPeriodicTaylorCertificate.abs_periodicMixed_isolatedTaylorError_fst_le
#print axioms VPSP.P2NSRSPeriodicTaylorCertificate.abs_periodicMixed_isolatedTaylorError_fst_le_quadratic
#print axioms VPSP.P2NSRSPeriodicTaylorCertificate.norm_periodicMixed_isolatedTaylorError_le_quadratic
#print axioms VPSP.P2NSRSPeriodicTaylorCertificate.periodicPlane_isolatedTaylorError_eq_transport_raw
#print axioms VPSP.P2NSRSPeriodicTaylorCertificate.norm_periodicPlane_isolatedTaylorError_le_quadratic
#print axioms VPSP.P2NSRSPeriodicTaylorCertificate.norm_periodicPlane_isolatedTaylorError_le_quadratic_plane
#print axioms VPSP.P2NSRSPeriodicTaylorCertificate.periodicIsolated_closedGridCertificate
#print axioms VPSP.P2NSRSPeriodicTaylorCertificate.periodicIsolated_canonicalTaylorIndex_le_64
#print axioms VPSP.P2NSRSPeriodicTaylorCertificate.periodicIsolated_canonicalTaylorRemainder_le_65
#print axioms VPSP.P2NSRSPeriodicTaylorCertificate.periodicIsolated_canonicalTaylorWindow_ge_inv_65
