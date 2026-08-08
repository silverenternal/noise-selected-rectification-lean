import Research.NoiseSelectedRectification.RadialTwistFullFixedCentreLimit

/-!
# The contracted-centre reference curve

This file records the exact affine dynamics of the deterministic centre used
in the fixed-centre posterior limit.  The increment identity is useful for a
future moving/fixed comparison, but it does **not** identify this curve with a
characteristic of `posteriorVelocity`.  That identification requires a
separate ODE construction and a tracking theorem.
-/

namespace VPSP.RadialTwistContractedReferenceCurve

open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistLocalPosteriorRescaling

noncomputable section

/-- The deterministic centre of the conditional Gaussian kernel. -/
def contractedReferenceCurve (κ c : ℝ) (x0 : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ouContractedInterpolation κ c t x0

/-- The reference curve has exactly constant secant slope.  This is an
algebraic identity; it does not assert that the slope equals the posterior
velocity along the curve. -/
theorem contractedReferenceCurve_sub_eq
    (κ c : ℝ) (x0 : ℝ × ℝ) (s t : ℝ) :
    contractedReferenceCurve κ c x0 t -
        contractedReferenceCurve κ c x0 s =
      (t - s) • terminalBaseDrift κ c x0 := by
  unfold contractedReferenceCurve ouContractedInterpolation terminalBaseDrift
  module

/-- Increment form of the constant-slope identity. -/
theorem contractedReferenceCurve_eq_add
    (κ c : ℝ) (x0 : ℝ × ℝ) (s t : ℝ) :
    contractedReferenceCurve κ c x0 t =
      contractedReferenceCurve κ c x0 s +
        (t - s) • terminalBaseDrift κ c x0 := by
  have h := contractedReferenceCurve_sub_eq κ c x0 s t
  exact sub_eq_iff_eq_add'.mp h

/-- The starting point is the retained deterministic coordinate, not the
fully refreshed random source. -/
theorem contractedReferenceCurve_zero
    (κ c : ℝ) (x0 : ℝ × ℝ) :
    contractedReferenceCurve κ c x0 0 = ouRetainedScale c • x0 := by
  simp [contractedReferenceCurve, ouContractedInterpolation]

/-- The reference curve ends at the prescribed radial-twist image. -/
theorem contractedReferenceCurve_one
    (κ c : ℝ) (x0 : ℝ × ℝ) :
    contractedReferenceCurve κ c x0 1 = affineRadialTwist κ x0 := by
  simp [contractedReferenceCurve, ouContractedInterpolation]

end

end VPSP.RadialTwistContractedReferenceCurve

#print axioms VPSP.RadialTwistContractedReferenceCurve.contractedReferenceCurve_sub_eq
#print axioms VPSP.RadialTwistContractedReferenceCurve.contractedReferenceCurve_eq_add
