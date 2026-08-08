import Research.NoiseSelectedRectification.GaussianRadialTwistFlow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Global-in-time strong `L²` dynamics of the radial Gaussian twist

The initial `L²` tangent proved in `GaussianRadialTwistFlow` is transported by
the exact Koopman group.  This file closes that propagation step: the genuine
geometric trajectory is strongly differentiable at every time, with derivative
the advected velocity.  No point-evaluation/Bochner--Fubini interchange is
used.
-/

namespace VPSP.GaussianRadialTwistGlobalLpFlow

open MeasureTheory
open scoped ENNReal
open VPSP.GaussianRadialTwistFlow
open VPSP.GaussianRadialTwistProbability

noncomputable section

/-- Koopman transport by one time slice, as a linear isometry of Gaussian
`L²`. -/
def koopman (κ t : ℝ) :=
  Lp.compMeasurePreservingₗᵢ (E := ℝ × ℝ) (p := (2 : ℝ≥0∞))
    ℝ (flow κ t)
    (flow_measurePreserving_standardGaussian κ t)

/-- The geometric trajectory obeys the same additive group law as the
pointwise flow.  The order on the right is the pullback/Koopman order. -/
theorem geometricTrajectoryLp_add (κ s t : ℝ) :
    geometricTrajectoryLp κ (s + t) =
      koopman κ t (geometricTrajectoryLp κ s) := by
  apply Lp.ext
  filter_upwards [
    geometricTrajectoryLp_coeFn κ (s + t),
    Lp.coeFn_compMeasurePreserving (geometricTrajectoryLp κ s)
      (flow_measurePreserving_standardGaussian κ t),
    (flow_measurePreserving_standardGaussian κ t).quasiMeasurePreserving.ae
      (geometricTrajectoryLp_coeFn κ s)] with z hl hr hs
  rw [hl]
  change flow κ (s + t) z =
    ((Lp.compMeasurePreserving (flow κ t)
      (flow_measurePreserving_standardGaussian κ t)
      (geometricTrajectoryLp κ s) : ℝ × ℝ → ℝ × ℝ) z)
  rw [hr]
  rw [Function.comp_apply, hs]
  exact flow_add κ s t z

@[simp] theorem koopman_velocity (κ t : ℝ) :
    koopman κ t (velocityLp κ) = advectedVelocityLp κ t := rfl

/-- Strong differentiability of the actual geometric Gaussian `L²` orbit at
every time.  This is obtained by transporting the already certified tangent
at zero through a fixed linear isometry and then translating time. -/
theorem hasDerivAt_geometricTrajectoryLp (κ t : ℝ) :
    HasDerivAt (geometricTrajectoryLp κ) (advectedVelocityLp κ t) t := by
  let U := koopman κ t
  have hcomp : HasDerivAt (fun h : ℝ => U (geometricTrajectoryLp κ h))
      (U (velocityLp κ)) 0 :=
    U.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_geometricTrajectoryLp_zero κ)
  have horbit : (fun h : ℝ => U (geometricTrajectoryLp κ h)) =
      fun h : ℝ => geometricTrajectoryLp κ (h + t) := by
    funext h
    exact (geometricTrajectoryLp_add κ h t).symm
  rw [horbit] at hcomp
  have hshift := hcomp.scomp_of_eq t
    ((hasDerivAt_id (x := t)).sub_const t) (by simp)
  have htranslated :
      ((fun h : ℝ => geometricTrajectoryLp κ (h + t)) ∘ fun x => id x - t) =
        geometricTrajectoryLp κ := by
    funext x
    simp
  rw [htranslated] at hshift
  simp only [one_smul] at hshift
  have hvelocity : U (velocityLp κ) = advectedVelocityLp κ t := by
    rfl
  rw [hvelocity] at hshift
  exact hshift

/-- Consequently the genuine geometric orbit and the separately constructed
Bochner primitive solve the same strong `L²` differential equation, although
this statement deliberately does not identify the two integrals by pointwise
evaluation. -/
theorem geometric_and_primitive_same_derivative (κ t : ℝ) :
    HasDerivAt (geometricTrajectoryLp κ) (advectedVelocityLp κ t) t ∧
      HasDerivAt (primitiveTrajectoryLp κ) (advectedVelocityLp κ t) t :=
  ⟨hasDerivAt_geometricTrajectoryLp κ t,
    hasDerivAt_primitiveTrajectoryLp κ t⟩

/-- Center the geometric orbit at its initial state so that it can be compared
directly with the zero-based Bochner primitive. -/
def centeredGeometricTrajectoryLp (κ t : ℝ) :=
  geometricTrajectoryLp κ t - geometricTrajectoryLp κ 0

theorem hasDerivAt_centeredGeometricTrajectoryLp (κ t : ℝ) :
    HasDerivAt (centeredGeometricTrajectoryLp κ)
      (advectedVelocityLp κ t) t := by
  change HasDerivAt
    (fun s : ℝ => geometricTrajectoryLp κ s - geometricTrajectoryLp κ 0)
    (advectedVelocityLp κ t) t
  have h := (hasDerivAt_geometricTrajectoryLp κ t).sub
    (hasDerivAt_const t (geometricTrajectoryLp κ 0))
  have h' := h.congr_deriv (sub_zero (advectedVelocityLp κ t))
  apply h'.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun s => by rfl

/-- The true geometric displacement equals the `L²`-valued Bochner primitive.
This is proved by global strong differentiability and uniqueness of primitives,
not by evaluating an `L²` Bochner integral pointwise. -/
theorem centeredGeometricTrajectoryLp_eq_primitive (κ : ℝ) :
    centeredGeometricTrajectoryLp κ = primitiveTrajectoryLp κ := by
  apply eq_of_fderiv_eq (𝕜 := ℝ) (x := (0 : ℝ))
  · intro t
    exact (hasDerivAt_centeredGeometricTrajectoryLp κ t).differentiableAt
  · intro t
    exact (hasDerivAt_primitiveTrajectoryLp κ t).differentiableAt
  · intro t
    exact
      (hasDerivAt_centeredGeometricTrajectoryLp κ t).hasFDerivAt.fderiv.trans
        (hasDerivAt_primitiveTrajectoryLp κ t).hasFDerivAt.fderiv.symm
  · simp [centeredGeometricTrajectoryLp, primitiveTrajectoryLp]

/-- The previously optional representative/Bochner bridge follows as a
corollary of uniqueness of the global strong solution. -/
theorem pointwiseIntegratedVelocityLp_eq_primitive (κ t : ℝ) :
    pointwiseIntegratedVelocityLp κ t = primitiveTrajectoryLp κ t := by
  rw [← centeredGeometricTrajectoryLp_eq_primitive κ]
  simpa [centeredGeometricTrajectoryLp] using
    (geometricTrajectoryLp_difference_eq_pointwiseIntegratedVelocityLp κ t).symm

end

end VPSP.GaussianRadialTwistGlobalLpFlow

#print axioms VPSP.GaussianRadialTwistGlobalLpFlow.geometricTrajectoryLp_add
#print axioms VPSP.GaussianRadialTwistGlobalLpFlow.hasDerivAt_geometricTrajectoryLp
#print axioms VPSP.GaussianRadialTwistGlobalLpFlow.geometric_and_primitive_same_derivative
#print axioms VPSP.GaussianRadialTwistGlobalLpFlow.centeredGeometricTrajectoryLp_eq_primitive
#print axioms VPSP.GaussianRadialTwistGlobalLpFlow.pointwiseIntegratedVelocityLp_eq_primitive
