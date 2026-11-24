import Research.NoiseSelectedRectification.N2PeriodicFullCertificateEquivariance20260927

/-! Exact analytic two-shift transport for the periodic forward map.
This leaves the chosen strict-IFT source field as a separate obligation. -/

namespace VPSP.N1PeriodicActualIFTProductTranslation20260927

open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.N2PeriodicFullCertificateEquivariance20260927

noncomputable section

/-- The plane two-shift is addition by a fixed vector. -/
theorem periodicPlaneTwoShift_eq_add (k : ℤ) (x : Plane) :
    periodicPlaneTwoShift k x = x + pairToPlane (2 * (k : ℝ), 0) := by
  rw [← pairToPlane_planeToPair x]
  simp only [periodicPlaneTwoShift, planeToPair_pairToPlane]
  calc
    pairToPlane ((planeToPair x).1 + 2 * (k : ℝ), (planeToPair x).2) =
        pairToPlane (planeToPair x + (2 * (k : ℝ), 0)) := by congr 1; ext <;> simp
    _ = pairToPlane (planeToPair x) + pairToPlane (2 * (k : ℝ), 0) := by
      rw [← pairToPlaneLinear_apply, ← pairToPlaneLinear_apply,
        ← pairToPlaneLinear_apply, map_add]

/-- A common two-shift preserves displacement exactly. -/
theorem periodicPlaneTwoShift_sub (k : ℤ) (x y : Plane) :
    periodicPlaneTwoShift k x - periodicPlaneTwoShift k y = x - y := by
  simp only [periodicPlaneTwoShift_eq_add]
  abel

/-- The actual nonlinear residual's first-order error is identical at every
integer translate. This is the analytic approximation estimate that can be
transported without any source selection assumption. -/
theorem forward_linearization_error_two_shift (k : ℤ) (base x y : Plane) :
    periodicPlaneForward (periodicPlaneTwoShift k x) -
      periodicPlaneForward (periodicPlaneTwoShift k y) -
      (fderiv ℝ periodicPlaneForward (periodicPlaneTwoShift k base))
        (periodicPlaneTwoShift k x - periodicPlaneTwoShift k y) =
    periodicPlaneForward x - periodicPlaneForward y -
      (fderiv ℝ periodicPlaneForward base) (x - y) := by
  rw [periodicPlaneForward_two_shift, periodicPlaneForward_two_shift,
    fderiv_periodicPlaneForward_two_shift, periodicPlaneTwoShift_sub]

/-- In particular, the first-order error norm is exactly periodic. -/
theorem forward_linearization_error_norm_two_shift (k : ℤ) (base x y : Plane) :
    ‖periodicPlaneForward (periodicPlaneTwoShift k x) -
      periodicPlaneForward (periodicPlaneTwoShift k y) -
      (fderiv ℝ periodicPlaneForward (periodicPlaneTwoShift k base))
        (periodicPlaneTwoShift k x - periodicPlaneTwoShift k y)‖ =
    ‖periodicPlaneForward x - periodicPlaneForward y -
      (fderiv ℝ periodicPlaneForward base) (x - y)‖ := by
  rw [forward_linearization_error_two_shift]

/-- Any verified approximation estimate for the actual forward map transports
to a two-shifted source with exactly the same constant. This constructs a
translated witness; it makes no claim about the source `Classical.choose`
selects independently at the shifted point. -/
theorem forward_approximatesLinearOn_two_shift
    (k : ℤ) (base : Plane) (s : Set Plane) (c : NNReal)
    (h : ApproximatesLinearOn periodicPlaneForward
      (fderiv ℝ periodicPlaneForward base) s c) :
    ApproximatesLinearOn periodicPlaneForward
      (fderiv ℝ periodicPlaneForward (periodicPlaneTwoShift k base))
      (periodicPlaneTwoShift k '' s) c := by
  intro x hx y hy
  rcases hx with ⟨x, hx, rfl⟩
  rcases hy with ⟨y, hy, rfl⟩
  rw [forward_linearization_error_norm_two_shift,
    periodicPlaneTwoShift_sub]
  exact h x hx y hy

end
end VPSP.N1PeriodicActualIFTProductTranslation20260927

#print axioms VPSP.N1PeriodicActualIFTProductTranslation20260927.forward_linearization_error_two_shift
#print axioms VPSP.N1PeriodicActualIFTProductTranslation20260927.forward_linearization_error_norm_two_shift
#print axioms VPSP.N1PeriodicActualIFTProductTranslation20260927.forward_approximatesLinearOn_two_shift
