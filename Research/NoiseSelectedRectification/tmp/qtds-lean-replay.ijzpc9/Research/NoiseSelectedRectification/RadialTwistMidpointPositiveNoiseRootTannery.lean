import Research.NoiseSelectedRectification.RadialTwistMidpointInfiniteRadialFibers
import Research.NoiseSelectedRectification.RadialTwistPreterminalRefreshLimitAtom

/-!
# Positive-refresh Tannery domination on the complete regular midpoint fiber

For `κ = π`, `t = 1/2`, and `z = (1,0)`, the complete zero-refresh fiber is
countably infinite.  This file attaches the **actual positive-refresh Gaussian
likelihood at each zero-refresh root** to the already proved Jacobian weight.
After removing the Gaussian peak, the root likelihood is exactly the
contracted-centre attenuation

`exp (-|G_c(x)-F(x)|² / (2 σ_c²))`.

The attenuation is at most one for every physical `c > 0`, tends to one as
`c -> 0+`, and therefore supplies one phase-uniform summable Tannery majorant
for all rising and descending regular roots simultaneously.  Both the scalar
root atoms and their vector drifts are assembled into the complete countable
quotient.

This is deliberately not called the full posterior theorem.  A normalized
kernel value at a root is the leading atom of a local inverse-chart integral;
identifying it with the actual integral still requires a phase-uniform family
of inverse charts, change of variables, and complement control.  In
particular, no caustic circle is included in this regular-fiber construction.
-/

namespace VPSP.RadialTwistMidpointPositiveNoiseRootTannery

open Filter Set Topology
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCoreJacobian
open VPSP.RadialTwistCoreOverlap
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPreterminalRefreshLimitAtom
open VPSP.RadialTwistCountableRegularBranchQuotient
open VPSP.RadialTwistMidpointInfiniteRadialFibers
open VPSP.PosteriorMultibranchQuotient

noncomputable section

local instance : Countable midpointPiFiber :=
  countable_midpointPiFiber.to_subtype

local instance : Nonempty midpointPiFiber :=
  ⟨⟨midpointDescendingRegularPreimage 0,
    (midpointDescendingRegularPreimage_spec 0).1⟩⟩

/-- Every point in the complete regular fiber has a genuine local inverse for
the actual zero-refresh midpoint map.  This exports the inverse-function
theorem witness that was previously used only to prove discreteness, and is
the per-branch chart required before defining local source integrals. -/
theorem exists_midpointPiFiber_localInverse (x : midpointPiFiber) :
    ∃ localInv : ℝ × ℝ → ℝ × ℝ,
      (∀ᶠ y in 𝓝 x.1,
        localInv (straightInterpolation Real.pi (1 / 2 : ℝ) y) = y) ∧
      (∀ᶠ z in 𝓝 ((1, 0) : ℝ × ℝ),
        straightInterpolation Real.pi (1 / 2 : ℝ) (localInv z) = z) := by
  let D : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    straightInterpolationDerivative Real.pi (1 / 2 : ℝ) x.1
  have hunit : IsUnit D.toLinearMap.det :=
    isUnit_iff_ne_zero.mpr (midpointPiFiber_det_ne_zero x.2)
  let eLin : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    LinearMap.equivOfIsUnitDet hunit
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := eLin.toContinuousLinearEquiv
  have he : (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) = D := by
    apply ContinuousLinearMap.ext
    intro y
    exact LinearMap.equivOfIsUnitDet_apply hunit y
  have hstrict : HasStrictFDerivAt
      (straightInterpolation Real.pi (1 / 2 : ℝ))
      (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) x.1 := by
    rw [he]
    exact hasStrictFDerivAt_straightInterpolation _ _ _
  let localInv : ℝ × ℝ → ℝ × ℝ :=
    hstrict.localInverse
      (straightInterpolation Real.pi (1 / 2 : ℝ)) e x.1
  refine ⟨localInv, ?_, ?_⟩
  · simpa [localInv] using hstrict.eventually_left_inverse
  · have hright := hstrict.eventually_right_inverse
    rw [x.2] at hright
    simpa [localInv] using hright

/-- The exact positive-refresh likelihood at a zero-refresh root, normalized
by the height of the planar Gaussian kernel. -/
def normalizedMidpointRootLikelihood (c : ℝ) (x : ℝ × ℝ) : ℝ :=
  (2 * Real.pi * ouPosteriorVariance c (1 / 2 : ℝ)) *
    additiveGaussianKernelReal (ouPosteriorVariance c (1 / 2 : ℝ))
      (ouContractedInterpolation Real.pi c (1 / 2 : ℝ) x) (1, 0)

/-- Contracted-centre attenuation written directly in the source geometry. -/
def midpointRootAttenuation (c : ℝ) (x : ℝ × ℝ) : ℝ :=
  Real.exp
    (-radiusSquared
        (ouContractedInterpolation Real.pi c (1 / 2 : ℝ) x -
          straightInterpolation Real.pi (1 / 2 : ℝ) x) /
      (2 * ouPosteriorVariance c (1 / 2 : ℝ)))

private theorem radiusSquared_neg (x : ℝ × ℝ) :
    radiusSquared (-x) = radiusSquared x := by
  unfold radiusSquared
  simp only [Prod.fst_neg, Prod.snd_neg]
  ring

/-- At an actual point of the complete regular fiber, the normalized
positive-refresh kernel is exactly the contracted-centre attenuation. -/
theorem normalizedMidpointRootLikelihood_eq_attenuation
    {c : ℝ} (hc : 0 < c) (x : midpointPiFiber) :
    normalizedMidpointRootLikelihood c x.1 =
      midpointRootAttenuation c x.1 := by
  have hv : 0 < ouPosteriorVariance c (1 / 2 : ℝ) :=
    ouPosteriorVariance_pos hc (by norm_num)
  have htarget :
      ((1, 0) : ℝ × ℝ) -
          ouContractedInterpolation Real.pi c (1 / 2 : ℝ) x.1 =
        -(ouContractedInterpolation Real.pi c (1 / 2 : ℝ) x.1 -
          straightInterpolation Real.pi (1 / 2 : ℝ) x.1) := by
    rw [x.2]
    abel
  unfold normalizedMidpointRootLikelihood midpointRootAttenuation
    additiveGaussianKernelReal
  rw [htarget, radiusSquared_neg]
  have hne : 2 * Real.pi * ouPosteriorVariance c (1 / 2 : ℝ) ≠ 0 := by
    positivity
  field_simp [hne]

theorem midpointRootAttenuation_pos
    {c : ℝ} (x : ℝ × ℝ) :
    0 < midpointRootAttenuation c x := by
  unfold midpointRootAttenuation
  positivity

/-- The actual root likelihood cannot exceed the Gaussian peak.  This is the
key bound that is uniform in both the positive noise level and the oscillation
phase. -/
theorem midpointRootAttenuation_le_one
    {c : ℝ} (hc : 0 < c) (x : ℝ × ℝ) :
    midpointRootAttenuation c x ≤ 1 := by
  unfold midpointRootAttenuation
  rw [Real.exp_le_one_iff]
  have hv : 0 < ouPosteriorVariance c (1 / 2 : ℝ) :=
    ouPosteriorVariance_pos hc (by norm_num)
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by unfold radiusSquared; positivity))
    (mul_nonneg (by norm_num) hv.le)

/-- Exact phase dependence of the physical root attenuation.  In particular,
remote roots are not merely bounded uniformly: positive refresh adds further
Gaussian damping proportional to their squared radius. -/
theorem midpointRootAttenuation_eq_physical
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (x : ℝ × ℝ) :
    midpointRootAttenuation c x =
      Real.exp
        (-(c * radiusSquared x /
          (2 * (1 + Real.sqrt (1 - c)) ^ 2))) := by
  have hshift := standardized_contracted_shift_eq hc hc1
    (by norm_num : (1 / 2 : ℝ) ≠ 1) Real.pi x
  unfold midpointRootAttenuation
  congr 1
  rw [neg_div, hshift]

/-- A simple global physical damping estimate.  The denominator in the exact
formula is at most eight because `sqrt(1-c) ≤ 1`. -/
theorem midpointRootAttenuation_le_exp_radius
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (x : ℝ × ℝ) :
    midpointRootAttenuation c x ≤
      Real.exp (-(c * radiusSquared x / 8)) := by
  rw [midpointRootAttenuation_eq_physical hc hc1]
  rw [Real.exp_le_exp]
  have hsqrt0 : 0 ≤ Real.sqrt (1 - c) := Real.sqrt_nonneg _
  have hsqrt1 : Real.sqrt (1 - c) ≤ 1 := by
    rw [Real.sqrt_le_one]
    linarith
  have hden0 : 0 < 2 * (1 + Real.sqrt (1 - c)) ^ 2 := by
    positivity
  have hden8 : 2 * (1 + Real.sqrt (1 - c)) ^ 2 ≤ 8 := by
    nlinarith [sq_nonneg (1 - Real.sqrt (1 - c))]
  have hnum : 0 ≤ c * radiusSquared x := by
    exact mul_nonneg hc.le (by unfold radiusSquared; positivity)
  have hquot : c * radiusSquared x / 8 ≤
      c * radiusSquared x /
        (2 * (1 + Real.sqrt (1 - c)) ^ 2) := by
    exact div_le_div_of_nonneg_left hnum hden0 hden8
  linarith

/-- Every fixed complete-fiber root retains unit normalized likelihood in the
vanishing-refresh limit. -/
theorem midpointRootAttenuation_tendsto_one (x : ℝ × ℝ) :
    Tendsto (fun c : ℝ => midpointRootAttenuation c x)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hshift := standardized_contracted_shift_tendsto_zero
    Real.pi (1 / 2 : ℝ) (by norm_num) x
  have hneg : Tendsto
      (fun c : ℝ =>
        -(radiusSquared
            (ouContractedInterpolation Real.pi c (1 / 2 : ℝ) x -
              straightInterpolation Real.pi (1 / 2 : ℝ) x) /
          (2 * ouPosteriorVariance c (1 / 2 : ℝ))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hshift.neg
  have hexp : Tendsto
      (fun c : ℝ => Real.exp
        (-(radiusSquared
            (ouContractedInterpolation Real.pi c (1 / 2 : ℝ) x -
              straightInterpolation Real.pi (1 / 2 : ℝ) x) /
          (2 * ouPosteriorVariance c (1 / 2 : ℝ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp 0)) :=
    Real.continuous_exp.continuousAt.tendsto.comp hneg
  simpa [midpointRootAttenuation, neg_div] using hexp

/-- The scalar positive-refresh root atom on the complete regular fiber. -/
def midpointPositiveNoiseRootDenominator
    (c : ℝ) (x : midpointPiFiber) : ℝ :=
  midpointRootAttenuation c x.1 *
    countableRegularBranchWeight completeMidpointPiRegularEnumeration x

/-- The vector positive-refresh root atom.  Its drift is the exact
zero-refresh branch drift; only its posterior likelihood changes with `c`. -/
def midpointPositiveNoiseRootNumerator
    (c : ℝ) (x : midpointPiFiber) : ℝ × ℝ :=
  midpointRootAttenuation c x.1 •
    (countableRegularBranchWeight completeMidpointPiRegularEnumeration x •
      countableRegularBranchDrift completeMidpointPiRegularEnumeration x)

/-- The same scalar atom on the explicit remote rising/descending phase
index.  This makes the phase-uniform estimate visible without passing through
the complete-fiber subtype. -/
def midpointRemotePositiveNoiseRootDenominator
    (c : ℝ) (i : ℕ × Bool) : ℝ :=
  midpointRootAttenuation c (midpointRemoteRegularPreimage i) *
    midpointRemoteBranchWeight i

/-- Every remote positive-noise root atom is controlled by the same geometric
majorant as its zero-noise Jacobian weight, uniformly over both branch signs. -/
theorem midpointRemotePositiveNoiseRootDenominator_le_majorant
    {c : ℝ} (hc : 0 < c) (i : ℕ × Bool) :
    midpointRemotePositiveNoiseRootDenominator c i ≤
      midpointRemoteBranchWeightMajorant i := by
  have hatt0 := (midpointRootAttenuation_pos
    (c := c) (midpointRemoteRegularPreimage i)).le
  have hatt1 := midpointRootAttenuation_le_one hc
    (midpointRemoteRegularPreimage i)
  have hw0 := midpointPiFiberBranchWeight_nonneg
    (midpointRemoteRegularPreimage i)
  calc
    midpointRemotePositiveNoiseRootDenominator c i ≤
        midpointRemoteBranchWeight i := by
      unfold midpointRemotePositiveNoiseRootDenominator
      exact mul_le_of_le_one_left hw0 hatt1
    _ ≤ midpointRemoteBranchWeightMajorant i :=
      midpointRemoteBranchWeight_le_majorant i

/-- The phase-explicit scalar family is summable at every positive noise
level; no truncation to finitely many oscillations is used. -/
theorem summable_midpointRemotePositiveNoiseRootDenominator
    {c : ℝ} (hc : 0 < c) :
    Summable (midpointRemotePositiveNoiseRootDenominator c) := by
  apply Summable.of_nonneg_of_le
  · intro i
    unfold midpointRemotePositiveNoiseRootDenominator
    exact mul_nonneg (midpointRootAttenuation_pos _).le
      (midpointPiFiberBranchWeight_nonneg _)
  · exact midpointRemotePositiveNoiseRootDenominator_le_majorant hc
  · exact summable_midpointRemoteBranchWeightMajorant

theorem midpointPositiveNoiseRootDenominator_tendsto
    (x : midpointPiFiber) :
    Tendsto (fun c : ℝ => midpointPositiveNoiseRootDenominator c x)
      (𝓝[>] (0 : ℝ))
      (𝓝 (countableRegularBranchWeight
        completeMidpointPiRegularEnumeration x)) := by
  simpa [midpointPositiveNoiseRootDenominator] using
    (midpointRootAttenuation_tendsto_one x.1).mul tendsto_const_nhds

theorem midpointPositiveNoiseRootNumerator_tendsto
    (x : midpointPiFiber) :
    Tendsto (fun c : ℝ => midpointPositiveNoiseRootNumerator c x)
      (𝓝[>] (0 : ℝ))
      (𝓝 (countableRegularBranchWeight
          completeMidpointPiRegularEnumeration x •
        countableRegularBranchDrift completeMidpointPiRegularEnumeration x)) := by
  simpa [midpointPositiveNoiseRootNumerator] using
    (midpointRootAttenuation_tendsto_one x.1).smul
      (tendsto_const_nhds : Tendsto
        (fun _c : ℝ =>
          countableRegularBranchWeight completeMidpointPiRegularEnumeration x •
            countableRegularBranchDrift completeMidpointPiRegularEnumeration x)
        (𝓝[>] (0 : ℝ))
        (𝓝 (countableRegularBranchWeight
            completeMidpointPiRegularEnumeration x •
          countableRegularBranchDrift completeMidpointPiRegularEnumeration x)))

/-- Phase-uniform scalar domination by the already summable zero-refresh
Jacobian weight. -/
theorem eventually_midpointPositiveNoiseRootDenominator_le_weight :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ x : midpointPiFiber,
      ‖midpointPositiveNoiseRootDenominator c x‖ ≤
        countableRegularBranchWeight completeMidpointPiRegularEnumeration x := by
  filter_upwards [self_mem_nhdsWithin] with c hc x
  have hatt0 := (midpointRootAttenuation_pos (c := c) x.1).le
  have hatt1 := midpointRootAttenuation_le_one hc x.1
  have hw0 := (countableRegularBranchWeight_pos
    completeMidpointPiRegularEnumeration x).le
  rw [midpointPositiveNoiseRootDenominator, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hatt0 hw0)]
  exact mul_le_of_le_one_left hw0 hatt1

/-- Phase-uniform vector domination by the norm of the already summable
zero-refresh branch numerator. -/
theorem eventually_norm_midpointPositiveNoiseRootNumerator_le :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ x : midpointPiFiber,
      ‖midpointPositiveNoiseRootNumerator c x‖ ≤
        ‖countableRegularBranchWeight completeMidpointPiRegularEnumeration x •
          countableRegularBranchDrift completeMidpointPiRegularEnumeration x‖ := by
  filter_upwards [self_mem_nhdsWithin] with c hc x
  have hatt0 := (midpointRootAttenuation_pos (c := c) x.1).le
  have hatt1 := midpointRootAttenuation_le_one hc x.1
  rw [midpointPositiveNoiseRootNumerator, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hatt0]
  exact mul_le_of_le_one_left (norm_nonneg _) hatt1

/-- Complete Tannery limit for the actual normalized positive-noise kernel
values at every regular root.  This closes the phase-uniform root-atom gate;
the local-integral chart theorem remains separate. -/
theorem completeMidpointPiRootLikelihoodVelocity_tendsto :
    Tendsto
      (fun c : ℝ =>
        branchVelocity
          (∑' x : midpointPiFiber, midpointPositiveNoiseRootNumerator c x)
          (∑' x : midpointPiFiber, midpointPositiveNoiseRootDenominator c x))
      (𝓝[>] (0 : ℝ))
      (𝓝 (branchVelocity
        (totalCountableRegularBranchNumerator
          completeMidpointPiRegularEnumeration)
        (totalCountableRegularBranchWeight
          completeMidpointPiRegularEnumeration))) := by
  apply VPSP.RadialTwistMidpointInfiniteRadialFibers.completeMidpointPiRegularVelocity_tendsto
    midpointPositiveNoiseRootDenominator
    (countableRegularBranchWeight completeMidpointPiRegularEnumeration)
    midpointPositiveNoiseRootNumerator
    (fun x =>
      ‖countableRegularBranchWeight completeMidpointPiRegularEnumeration x •
        countableRegularBranchDrift completeMidpointPiRegularEnumeration x‖)
  · exact summable_completeMidpointPiRegularBranchWeight
  · exact summable_completeMidpointPiRegularBranchNumerator.norm
  · exact midpointPositiveNoiseRootDenominator_tendsto
  · exact midpointPositiveNoiseRootNumerator_tendsto
  · exact eventually_midpointPositiveNoiseRootDenominator_le_weight
  · exact eventually_norm_midpointPositiveNoiseRootNumerator_le

end

end VPSP.RadialTwistMidpointPositiveNoiseRootTannery

#print axioms VPSP.RadialTwistMidpointPositiveNoiseRootTannery.normalizedMidpointRootLikelihood_eq_attenuation
#print axioms VPSP.RadialTwistMidpointPositiveNoiseRootTannery.exists_midpointPiFiber_localInverse
#print axioms VPSP.RadialTwistMidpointPositiveNoiseRootTannery.eventually_midpointPositiveNoiseRootDenominator_le_weight
#print axioms VPSP.RadialTwistMidpointPositiveNoiseRootTannery.completeMidpointPiRootLikelihoodVelocity_tendsto
