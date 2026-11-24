import Research.NoiseSelectedRectification.RadialTwistMidpointOddNumeratorCancellation
import Research.NoiseSelectedRectification.RadialTwistPositiveNoiseVelocity
import Research.NoiseSelectedRectification.RadialTwistDissipation

/-!
# Exact midpoint posterior velocity at the contracted centre

At midpoint time and observation zero, the full radial-twist posterior
numerator vanishes by source-reflection symmetry.  The actual posterior
denominator is nevertheless strictly positive at every positive refresh
level.  Hence the genuine posterior quotient, with all source branches still
present, is exactly zero.  Its one-sided zero-refresh limit is consequently
zero as well.

This file proves an exact symmetry statement.  It does not assert a
Morse--Bott expansion or discard the non-core source branch.
-/

namespace VPSP.RadialTwistMidpointPosteriorVelocity

open Filter MeasureTheory Set
open scoped Topology
open VPSP.PosteriorMultibranchQuotient
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistMidpointOddNumeratorCancellation
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistDissipation

noncomputable section

/-- The complete midpoint posterior has a positive normalizer while its
actual full-source conditional velocity is exactly zero.  Packaging the two
facts together records that this is a genuine quotient identity, not a
zero-over-zero convention. -/
theorem midpoint_denominator_pos_and_velocity_zero
    {κ c : ℝ} (hc : 0 < c) :
    0 < posteriorDenominatorReal κ c (1 / 2 : ℝ) (0 : ℝ × ℝ) ∧
      posteriorVelocity κ c (1 / 2 : ℝ) (0 : ℝ × ℝ) = 0 := by
  constructor
  · exact posteriorDenominatorReal_pos hc (by norm_num) (0 : ℝ × ℝ)
  · unfold posteriorVelocity branchVelocity
    rw [midpoint_posteriorNumerator_zero hc]
    exact smul_zero _

/-- Exact vanishing of the actual posterior velocity for every positive
refresh level at midpoint time and observation zero. -/
theorem midpoint_posteriorVelocity_zero
    {κ c : ℝ} (hc : 0 < c) :
    posteriorVelocity κ c (1 / 2 : ℝ) (0 : ℝ × ℝ) = 0 :=
  (midpoint_denominator_pos_and_velocity_zero hc).2

/-- The positive-refresh midpoint posterior velocity converges to zero as the
refresh level tends to zero from the right.  This follows from exact
finite-noise cancellation, rather than a numerator/denominator rate estimate.
-/
theorem tendsto_midpoint_posteriorVelocity_nhdsGT_zero
    (κ : ℝ) :
    Tendsto
      (fun c : ℝ => posteriorVelocity κ c (1 / 2 : ℝ) (0 : ℝ × ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ × ℝ)) := by
  have heq :
      (fun c : ℝ => posteriorVelocity κ c (1 / 2 : ℝ) (0 : ℝ × ℝ)) =ᶠ[𝓝[>] 0]
        (fun _c : ℝ => (0 : ℝ × ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact midpoint_posteriorVelocity_zero hc
  exact tendsto_const_nhds.congr' heq.symm

/-! ## Exact geometric parent facts for the midpoint caustic -/

/-- Squared radii at which the radial twist angle is an odd integral multiple
of `π`.  Nonnegativity is included so every member is an admissible squared
Euclidean radius. -/
def midpointCausticRadiusSqSet (κ : ℝ) : Set ℝ :=
  {R | 0 ≤ R ∧ ∃ n : ℤ,
    affineProfile κ R = (n : ℝ) * (2 * Real.pi) + Real.pi}

/-- Every circle whose squared radius belongs to the exact caustic set is
collapsed by the zero-noise midpoint interpolation. -/
theorem midpointInterpolation_eq_zero_of_radiusSq_mem
    {κ R : ℝ} (hR : R ∈ midpointCausticRadiusSqSet κ)
    (x : ℝ × ℝ) (hx : radiusSquared x = R) :
    midpointInterpolation κ x = (0, 0) := by
  rcases hR.2 with ⟨n, hn⟩
  have hsin :
      Real.sin ((n : ℝ) * (2 * Real.pi) + Real.pi) = 0 := by
    rw [add_comm, Real.sin_add_int_mul_two_pi]
    exact Real.sin_pi
  have hcos :
      Real.cos ((n : ℝ) * (2 * Real.pi) + Real.pi) = -1 := by
    exact Real.cos_int_mul_two_pi_add_pi n
  unfold midpointInterpolation affineRadialTwist radialTwist rotate
  rw [hx, hn]
  simp [hsin, hcos]

section AxisNormalDerivative

attribute [local instance 2000] SeminormedAddCommGroup.toAddCommGroup
attribute [local instance 3000] NormedAddCommGroup.toAddCommGroup
attribute [local instance 2000] NormedSpace.toModule

local instance radialRealNormedSpace : NormedSpace ℝ ℝ :=
  RCLike.toInnerProductSpaceReal.toNormedSpace

/-- The oriented normal trace of the midpoint map along the positive
coordinate axis.  The minus sign chooses the normal for which the derivative
at every odd-`π` caustic is `κ r²`. -/
def midpointAxisOrientedNormalTrace (κ r : ℝ) : ℝ :=
  -(r * Real.sin (affineProfile κ (r ^ 2)) / 2)

/-- The scalar trace is exactly the selected oriented normal coordinate of the
actual midpoint interpolation on the coordinate axis. -/
theorem midpointAxisOrientedNormalTrace_eq (κ r : ℝ) :
    midpointAxisOrientedNormalTrace κ r =
      -(midpointInterpolation κ (r, 0)).2 := by
  simp [midpointAxisOrientedNormalTrace, midpointInterpolation,
    affineRadialTwist, radialTwist, rotate, radiusSquared]
  ring

/-- Exact derivative of the oriented axis-normal trace before imposing the
caustic equation. -/
theorem hasDerivAt_midpointAxisOrientedNormalTrace (κ r : ℝ) :
    HasDerivAt (midpointAxisOrientedNormalTrace κ)
      (-((1 * Real.sin (affineProfile κ (r ^ 2)) +
        r * (Real.cos (affineProfile κ (r ^ 2)) * (κ * (2 * r)))) / 2)) r := by
  have hphase :
      HasDerivAt (fun s : ℝ => affineProfile κ (s ^ 2)) (κ * (2 * r)) r := by
    have hpow := hasDerivAt_pow 2 r
    have hscaled := (hpow.sub_const 4).const_mul κ
    simpa only [affineProfile, Nat.cast_ofNat, Nat.reduceSub, pow_one] using hscaled
  have hsin := (Real.hasDerivAt_sin (affineProfile κ (r ^ 2))).comp r hphase
  have htrace := (((hasDerivAt_id r).mul hsin).div_const 2).neg
  unfold midpointAxisOrientedNormalTrace
  have hfun :
      (-fun x : ℝ =>
        (((id : ℝ → ℝ) *
          (Real.sin ∘ fun s : ℝ => affineProfile κ (s ^ 2))) x / 2)) =
        (fun s : ℝ => -(s * Real.sin (affineProfile κ (s ^ 2)) / 2)) := by
    funext s
    rfl
  rw [hfun] at htrace
  exact htrace

/-- At every signed axis parameter whose square lies in the exact caustic set,
the selected radial normal derivative is the scalar `κ r²`.  This is only the
first normal derivative identity needed by a later caustic analysis. -/
theorem hasDerivAt_midpointAxisOrientedNormalTrace_of_caustic
    {κ r : ℝ} (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ) :
    HasDerivAt (midpointAxisOrientedNormalTrace κ) (κ * r ^ 2) r := by
  rcases hradius.2 with ⟨n, hn⟩
  have hsin :
      Real.sin (affineProfile κ (r ^ 2)) = 0 := by
    rw [hn]
    rw [add_comm, Real.sin_add_int_mul_two_pi]
    exact Real.sin_pi
  have hcos :
      Real.cos (affineProfile κ (r ^ 2)) = -1 := by
    rw [hn]
    exact Real.cos_int_mul_two_pi_add_pi n
  convert hasDerivAt_midpointAxisOrientedNormalTrace κ r using 1
  rw [hsin, hcos]
  ring

end AxisNormalDerivative

end

end VPSP.RadialTwistMidpointPosteriorVelocity

#print axioms VPSP.RadialTwistMidpointPosteriorVelocity.midpoint_denominator_pos_and_velocity_zero
#print axioms VPSP.RadialTwistMidpointPosteriorVelocity.midpoint_posteriorVelocity_zero
#print axioms VPSP.RadialTwistMidpointPosteriorVelocity.tendsto_midpoint_posteriorVelocity_nhdsGT_zero
#print axioms VPSP.RadialTwistMidpointPosteriorVelocity.midpointInterpolation_eq_zero_of_radiusSq_mem
#print axioms VPSP.RadialTwistMidpointPosteriorVelocity.hasDerivAt_midpointAxisOrientedNormalTrace
#print axioms VPSP.RadialTwistMidpointPosteriorVelocity.hasDerivAt_midpointAxisOrientedNormalTrace_of_caustic
