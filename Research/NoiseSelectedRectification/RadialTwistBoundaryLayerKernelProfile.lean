import Research.NoiseSelectedRectification.OUPosteriorBoundaryLayer
import Research.NoiseSelectedRectification.RadialTwistOUCoreBoundaryLayer

/-!
# Local kernel profile for the radial-twist boundary layer

This file identifies the pointwise Gaussian profile seen at the contracted
centre of a fixed source point.  The proof is deliberately factored into the
directional linearization of the nonlinear twist, the rescaled contracted
centre displacement, and the exact two-dimensional kernel cancellation.

The result is pointwise in the boundary-layer coordinate `xi`.  It is not a
uniform-on-compacts statement and does not by itself justify passage under an
integral or a posterior quotient.
-/

namespace VPSP.RadialTwistBoundaryLayerKernelProfile

open Filter Topology
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.OUPosteriorBoundaryLayer
open VPSP.RadialTwistOUContractedMap

noncomputable section

/-- Difference of contracted centres for a source displacement `epsilon xi`. -/
def boundaryLayerCentreDisplacement
    (kappa c epsilon : ℝ) (x0 xi : ℝ × ℝ) : ℝ × ℝ :=
  ouContractedInterpolation kappa c (1 - epsilon) (x0 + epsilon • xi) -
    ouContractedInterpolation kappa c (1 - epsilon) x0

/-- The contracted-centre displacement in boundary-layer coordinates. -/
def rescaledBoundaryLayerCentreDisplacement
    (kappa c epsilon : ℝ) (x0 xi : ℝ × ℝ) : ℝ × ℝ :=
  epsilon⁻¹ • boundaryLayerCentreDisplacement kappa c epsilon x0 xi

/-- The limiting planar Gaussian profile after cancellation of the kernel
height by the two-dimensional boundary-layer area scale. -/
def boundaryLayerGaussianProfile (c q : ℝ) : ℝ :=
  (2 * Real.pi * c)⁻¹ * Real.exp (-q / (2 * c))

/-- Squared Euclidean radius is homogeneous of degree two. -/
theorem radiusSquared_smul (a : ℝ) (x : ℝ × ℝ) :
    radiusSquared (a • x) = a ^ 2 * radiusSquared x := by
  simp [radiusSquared, smul_eq_mul]
  ring

/-- The nonlinear twist secant in a fixed direction converges to the actual
Fréchet derivative. -/
theorem affineRadialTwist_boundaryLayer_secant_tendsto
    (kappa : ℝ) (x0 xi : ℝ × ℝ) :
    Tendsto
      (fun epsilon : ℝ => epsilon⁻¹ •
        (affineRadialTwist kappa (x0 + epsilon • xi) -
          affineRadialTwist kappa x0))
      (𝓝[>] (0 : ℝ))
      (𝓝 (affineRadialTwistDerivative kappa x0 xi)) := by
  have hderiv := (hasFDerivAt_affineRadialTwist kappa x0).lim_real xi
  have hcomp := hderiv.comp tendsto_inv_nhdsGT_zero
  simpa [Function.comp_def] using hcomp

/-- Exact algebraic decomposition of the rescaled contracted-centre
displacement into a vanishing OU term and the nonlinear twist secant. -/
theorem rescaledBoundaryLayerCentreDisplacement_eq
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0)
    (kappa c : ℝ) (x0 xi : ℝ × ℝ) :
    rescaledBoundaryLayerCentreDisplacement kappa c epsilon x0 xi =
      (epsilon * ouRetainedScale c) • xi +
        (1 - epsilon) •
          (epsilon⁻¹ •
            (affineRadialTwist kappa (x0 + epsilon • xi) -
              affineRadialTwist kappa x0)) := by
  ext <;>
    simp [rescaledBoundaryLayerCentreDisplacement,
      boundaryLayerCentreDisplacement, ouContractedInterpolation,
      smul_eq_mul] <;>
    field_simp [hepsilon] <;>
    ring

/-- At a fixed boundary-layer coordinate, the rescaled contracted centre is
governed by the derivative of the terminal radial twist. -/
theorem rescaledBoundaryLayerCentreDisplacement_tendsto
    (kappa c : ℝ) (x0 xi : ℝ × ℝ) :
    Tendsto
      (fun epsilon : ℝ =>
        rescaledBoundaryLayerCentreDisplacement kappa c epsilon x0 xi)
      (𝓝[>] (0 : ℝ))
      (𝓝 (affineRadialTwistDerivative kappa x0 xi)) := by
  have hfirst : Tendsto
      (fun epsilon : ℝ => (epsilon * ouRetainedScale c) • xi)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcontinuous : ContinuousAt
        (fun epsilon : ℝ => (epsilon * ouRetainedScale c) • xi) 0 := by
      fun_prop
    have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := inf_le_left
    have ht := hcontinuous.tendsto.mono_left hmono
    simpa using ht
  have hcoefficient : Tendsto (fun epsilon : ℝ => 1 - epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hcontinuous : ContinuousAt (fun epsilon : ℝ => 1 - epsilon) 0 := by
      fun_prop
    have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := inf_le_left
    have ht := hcontinuous.tendsto.mono_left hmono
    simpa using ht
  have hsecant := affineRadialTwist_boundaryLayer_secant_tendsto kappa x0 xi
  have hsum := hfirst.add (hcoefficient.smul hsecant)
  have hsum' : Tendsto
      (fun epsilon : ℝ =>
        (epsilon * ouRetainedScale c) • xi +
          (1 - epsilon) •
            (epsilon⁻¹ •
              (affineRadialTwist kappa (x0 + epsilon • xi) -
                affineRadialTwist kappa x0)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (affineRadialTwistDerivative kappa x0 xi)) := by
    simpa using hsum
  apply hsum'.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hepsilon0 : epsilon ≠ 0 := ne_of_gt hepsilon
  rw [rescaledBoundaryLayerCentreDisplacement_eq hepsilon0]

/-- Exact degree-two scaling of the contracted-centre squared displacement. -/
theorem radiusSquared_boundaryLayerCentreDisplacement
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0)
    (kappa c : ℝ) (x0 xi : ℝ × ℝ) :
    radiusSquared (boundaryLayerCentreDisplacement kappa c epsilon x0 xi) =
      epsilon ^ 2 *
        radiusSquared
          (rescaledBoundaryLayerCentreDisplacement kappa c epsilon x0 xi) := by
  have hrecover :
      boundaryLayerCentreDisplacement kappa c epsilon x0 xi =
        epsilon •
          rescaledBoundaryLayerCentreDisplacement kappa c epsilon x0 xi := by
    simp [rescaledBoundaryLayerCentreDisplacement, hepsilon]
  rw [hrecover, radiusSquared_smul]

/-- The squared rescaled displacement converges to the quadratic profile of
the terminal derivative. -/
theorem radiusSquared_rescaledBoundaryLayerCentreDisplacement_tendsto
    (kappa c : ℝ) (x0 xi : ℝ × ℝ) :
    Tendsto
      (fun epsilon : ℝ => radiusSquared
        (rescaledBoundaryLayerCentreDisplacement kappa c epsilon x0 xi))
      (𝓝[>] (0 : ℝ))
      (𝓝 (radiusSquared (affineRadialTwistDerivative kappa x0 xi))) := by
  have hradius : Continuous radiusSquared := by
    unfold radiusSquared
    fun_prop
  exact hradius.continuousAt.tendsto.comp
    (rescaledBoundaryLayerCentreDisplacement_tendsto kappa c x0 xi)

/-- For nonzero endpoint gap, the area-rescaled posterior kernel is exactly
the Gaussian profile evaluated at the rescaled contracted displacement. -/
theorem boundaryLayerKernelProfile_exact
    {c epsilon : ℝ} (hc : c ≠ 0) (hepsilon : epsilon ≠ 0)
    (kappa : ℝ) (x0 xi : ℝ × ℝ) :
    epsilon ^ 2 * posteriorKernelReal c (1 - epsilon)
        (radiusSquared
          (boundaryLayerCentreDisplacement kappa c epsilon x0 xi)) =
      boundaryLayerGaussianProfile c
        (radiusSquared
          (rescaledBoundaryLayerCentreDisplacement kappa c epsilon x0 xi)) := by
  rw [radiusSquared_boundaryLayerCentreDisplacement hepsilon]
  exact boundaryLayerKernel_exact hc hepsilon

/-- Pointwise local kernel-profile limit at the contracted centre.  It uses
the true derivative of the nonlinear radial twist rather than an identity-map
surrogate. -/
theorem boundaryLayerKernelProfile_tendsto
    {c : ℝ} (hc : 0 < c)
    (kappa : ℝ) (x0 xi : ℝ × ℝ) :
    Tendsto
      (fun epsilon : ℝ =>
        epsilon ^ 2 * posteriorKernelReal c (1 - epsilon)
          (radiusSquared
            (boundaryLayerCentreDisplacement kappa c epsilon x0 xi)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (boundaryLayerGaussianProfile c
        (radiusSquared (affineRadialTwistDerivative kappa x0 xi)))) := by
  have hprofileContinuous : Continuous (boundaryLayerGaussianProfile c) := by
    unfold boundaryLayerGaussianProfile
    fun_prop
  have hprofile := hprofileContinuous.continuousAt.tendsto.comp
    (radiusSquared_rescaledBoundaryLayerCentreDisplacement_tendsto
      kappa c x0 xi)
  apply hprofile.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  exact (boundaryLayerKernelProfile_exact (ne_of_gt hc) (ne_of_gt hepsilon)
    kappa x0 xi).symm

end

end VPSP.RadialTwistBoundaryLayerKernelProfile

#print axioms VPSP.RadialTwistBoundaryLayerKernelProfile.affineRadialTwist_boundaryLayer_secant_tendsto
#print axioms VPSP.RadialTwistBoundaryLayerKernelProfile.rescaledBoundaryLayerCentreDisplacement_tendsto
#print axioms VPSP.RadialTwistBoundaryLayerKernelProfile.boundaryLayerKernelProfile_tendsto
