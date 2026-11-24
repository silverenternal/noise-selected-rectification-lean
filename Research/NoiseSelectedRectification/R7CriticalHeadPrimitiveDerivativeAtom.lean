import Research.NoiseSelectedRectification.R7LogTailCriticalHeadIntegralAtom

/-!
# Critical scalar log-tail: root-normalized head primitive derivative

The exact local derivative identity for the positive-root head primitive.
This module is intentionally pointwise and contains no integration claim.
-/

namespace VPSP.R7CriticalHeadPrimitiveDerivativeAtom

noncomputable section

/-- Root-normalized head primitive. -/
def criticalHeadPrimitive (T t : ℝ) : ℝ :=
  Real.exp (t - T) * (1 + T) * Real.sqrt t / (Real.sqrt (1 + t)) ^ 3

/-- Exact derivative of the root-normalized critical head primitive. -/
theorem hasDerivAt_criticalHeadPrimitive {T t : ℝ} (ht : 0 < t) :
    HasDerivAt (criticalHeadPrimitive T)
      (Real.exp (t - T) * (1 + T) /
        (2 * Real.sqrt t * (Real.sqrt (1 + t)) ^ 3) *
        ((2 * t ^ 2 + 1) / (1 + t))) t := by
  have htne : t ≠ 0 := ne_of_gt ht
  have h1t : 0 < 1 + t := by linarith
  have hsqrt_t_pos : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsqrt_t_ne : Real.sqrt t ≠ 0 := ne_of_gt hsqrt_t_pos
  have hsqrt_1t_pos : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.2 h1t
  have hsqrt_1t_ne : Real.sqrt (1 + t) ≠ 0 := ne_of_gt hsqrt_1t_pos
  have hsquare_t : (Real.sqrt t) ^ 2 = t := (Real.sq_sqrt ht.le)
  have hsquare_1t : (Real.sqrt (1 + t)) ^ 2 = 1 + t := Real.sq_sqrt h1t.le
  have hsub : HasDerivAt (fun x : ℝ => x - T) 1 t :=
    (hasDerivAt_id t).sub_const T
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (x - T)) (Real.exp (t - T)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (t - T)).comp t hsub
  have hsqrt_t : HasDerivAt (fun x : ℝ => Real.sqrt x) (1 / (2 * Real.sqrt t)) t := by
    simpa [one_div] using (hasDerivAt_id t).sqrt htne
  have hadd : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
    rw [show (fun x : ℝ => 1 + x) = ((fun _ : ℝ => 1) + id) by
      funext x
      rfl]
    simpa only [zero_add] using (hasDerivAt_const t 1).add (hasDerivAt_id t)
  have hsqrt_1t : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x))
      (1 / (2 * Real.sqrt (1 + t))) t := by
    simpa [one_div] using hadd.sqrt h1t.ne'
  have hraw := ((hexp.mul_const (1 + T)).mul hsqrt_t).div (hsqrt_1t.pow 3)
  have hraw' := hraw (pow_ne_zero 3 hsqrt_1t_ne)
  have hfun :
      ((fun y : ℝ => Real.exp (y - T) * (1 + T)) * fun x : ℝ => Real.sqrt x) /
          (fun x : ℝ => Real.sqrt (1 + x)) ^ 3 =
        (fun x : ℝ => Real.exp (x - T) * (1 + T) * Real.sqrt x /
          (Real.sqrt (1 + x)) ^ 3) := by
    ext x
    simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  rw [hfun] at hraw'
  simp only [Pi.mul_apply, Pi.pow_apply] at hraw'
  change HasDerivAt
      (fun x : ℝ => Real.exp (x - T) * (1 + T) * Real.sqrt x /
        (Real.sqrt (1 + x)) ^ 3)
      (((Real.exp (t - T) * (1 + T) * Real.sqrt t +
          Real.exp (t - T) * (1 + T) * (1 / (2 * Real.sqrt t))) *
          (Real.sqrt (1 + t)) ^ 3 -
        (Real.exp (t - T) * (1 + T) * Real.sqrt t) *
          (3 * (Real.sqrt (1 + t)) ^ (3 - 1) *
            (1 / (2 * Real.sqrt (1 + t))))) /
        ((Real.sqrt (1 + t)) ^ 3) ^ 2) t at hraw'
  have hderiv_eq :
      Real.exp (t - T) * (1 + T) /
          (2 * Real.sqrt t * (Real.sqrt (1 + t)) ^ 3) *
          ((2 * t ^ 2 + 1) / (1 + t)) =
      ((Real.exp (t - T) * (1 + T) * Real.sqrt t +
          Real.exp (t - T) * (1 + T) * (1 / (2 * Real.sqrt t))) *
          (Real.sqrt (1 + t)) ^ 3 -
        (Real.exp (t - T) * (1 + T) * Real.sqrt t) *
          (3 * (Real.sqrt (1 + t)) ^ (3 - 1) *
            (1 / (2 * Real.sqrt (1 + t))))) /
        ((Real.sqrt (1 + t)) ^ 3) ^ 2 := by
    have hcub : (Real.sqrt (1 + t)) ^ 3 = Real.sqrt (1 + t) * (1 + t) := by
      calc
        (Real.sqrt (1 + t)) ^ 3 = Real.sqrt (1 + t) * (Real.sqrt (1 + t)) ^ 2 := by ring
        _ = Real.sqrt (1 + t) * (1 + t) := by rw [hsquare_1t]
    rw [hcub]
    field_simp [hsqrt_t_ne, hsqrt_1t_ne]
    ring_nf
    rw [hsquare_t, hsquare_1t]
    ring
  rw [hderiv_eq]
  exact hraw'


/-- The derivative equality in `deriv` form. -/
theorem deriv_criticalHeadPrimitive {T t : ℝ} (ht : 0 < t) :
    deriv (criticalHeadPrimitive T) t =
      Real.exp (t - T) * (1 + T) /
        (2 * Real.sqrt t * (Real.sqrt (1 + t)) ^ 3) *
        ((2 * t ^ 2 + 1) / (1 + t)) :=
  (hasDerivAt_criticalHeadPrimitive ht).deriv

end
end VPSP.R7CriticalHeadPrimitiveDerivativeAtom

#print axioms VPSP.R7CriticalHeadPrimitiveDerivativeAtom.hasDerivAt_criticalHeadPrimitive
#print axioms VPSP.R7CriticalHeadPrimitiveDerivativeAtom.deriv_criticalHeadPrimitive
