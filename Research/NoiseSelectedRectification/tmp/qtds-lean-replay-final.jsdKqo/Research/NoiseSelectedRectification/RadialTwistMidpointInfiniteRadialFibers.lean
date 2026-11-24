import Research.NoiseSelectedRectification.RadialTwistMidpointPosteriorVelocity
import Research.NoiseSelectedRectification.RadialTwistOUContractedSurjectivity
import Research.NoiseSelectedRectification.RadialTwistCountableRegularBranchQuotient
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Infinite radial oscillation at the radial-twist midpoint

This file is the intended-object negative gate for any finite-full-fiber
regular-value theorem.  For the explicit choice `κ = π`, the midpoint radial
amplitude, written in the squared-radius coordinate `R`, is

`sqrt R * |cos (π (R - 4) / 2)|`.

On every interval `[4 + 2n, 5 + 2n]` it decreases from at least one to zero,
so it assumes the value one.  The intervals are disjoint, giving arbitrarily
large finite families of distinct radial solutions.  Consequently a finite
branch quotient can only be a local/truncated parent unless a separate global
fiber theorem proves otherwise.

Both half-periods are classified exactly: there is one rising and one
descending level-one root, hence at most two roots in every full remote
period.  Rotation equivariance and a direct kernel argument then give the
unique angular lift to the fixed observation `(1, 0)`.  The complete fiber is
infinite but discrete, countable, locally finite on compact sets, and entirely
noncritical; its low-radius prefix is finite.

The two remote branch families are exhaustive and their actual
Jacobian-weighted Gaussian scalar masses and vector numerators admit explicit
summable geometric majorants.  After adjoining the finite low-radius prefix,
these estimates prove summability on a complete countable enumeration of the
full fiber and instantiate the countable Tannery quotient.  What remains for
the positive-noise limit is the eventually uniform domination of its
parameter-dependent local branch contributions.
-/

namespace VPSP.RadialTwistMidpointInfiniteRadialFibers

open Filter Set Topology
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistDissipation
open VPSP.RadialTwistCoreJacobian
open VPSP.RadialTwistCoreOverlap
open VPSP.RadialTwistOUContractedSurjectivity
open VPSP.RadialTwistCountableRegularBranchQuotient
open VPSP.PosteriorMultibranchQuotient

noncomputable section

/-- Midpoint output-radius amplitude in the source squared-radius variable
for the explicit twist strength `κ = π`. -/
def midpointRadialAmplitudeSq (R : ℝ) : ℝ :=
  Real.sqrt R * |Real.cos (Real.pi * (R - 4) / 2)|

/-- Squared midpoint radial output, without the square root or absolute value. -/
def midpointRadialEnergy (R : ℝ) : ℝ :=
  R * Real.cos (Real.pi * (R - 4) / 2) ^ 2

/-- Remote level-one radial roots.  The cutoff isolates the regime where the
explicit determinant lower bound is uniform. -/
def remoteMidpointRadialRoots : Set ℝ :=
  {R | 4 ≤ R ∧ midpointRadialEnergy R = 1}

/-- The remote part of the actual fixed vector fiber. -/
def remoteMidpointPiFiber : Set (ℝ × ℝ) :=
  {x |
    straightInterpolation Real.pi (1 / 2 : ℝ) x = (1, 0) ∧
    4 ≤ radiusSquared x}

/-- The complete fixed-target midpoint fiber. -/
def midpointPiFiber : Set (ℝ × ℝ) :=
  {x | straightInterpolation Real.pi (1 / 2 : ℝ) x = (1, 0)}

/-- The bounded prefix omitted by `remoteMidpointPiFiber`. -/
def lowMidpointPiFiber : Set (ℝ × ℝ) :=
  {x | x ∈ midpointPiFiber ∧ radiusSquared x ≤ 4}

theorem midpointRadialAmplitudeSq_sq_eq_energy
    {R : ℝ} (hR : 0 ≤ R) :
    midpointRadialAmplitudeSq R ^ 2 = midpointRadialEnergy R := by
  unfold midpointRadialAmplitudeSq midpointRadialEnergy
  rw [mul_pow, sq_abs, Real.sq_sqrt hR]

theorem midpointRadialAmplitudeSq_eq_one_of_energy_eq_one
    {R : ℝ} (hR : 0 ≤ R) (henergy : midpointRadialEnergy R = 1) :
    midpointRadialAmplitudeSq R = 1 := by
  have hsquare := midpointRadialAmplitudeSq_sq_eq_energy hR
  have hamplitude_nonneg : 0 ≤ midpointRadialAmplitudeSq R := by
    unfold midpointRadialAmplitudeSq
    positivity
  rw [henergy] at hsquare
  nlinarith

/-- The zero-noise midpoint commutes with planar rotations.  This local lemma
keeps the full-fiber obstruction independent of the later caustic remainder
development. -/
theorem midpointInterpolation_rotate (κ φ : ℝ) (x : ℝ × ℝ) :
    midpointInterpolation κ (rotate φ x) =
      rotate φ (midpointInterpolation κ x) := by
  unfold midpointInterpolation affineRadialTwist radialTwist
  rw [radiusSquared_rotate]
  ext <;>
    simp [rotate] <;>
    ring_nf

/-- The scalar amplitude is not an invented proxy: its square is exactly the
squared output radius of the actual midpoint interpolation on the positive
source axis. -/
theorem radiusSquared_midpointInterpolation_pi_axis
    (R : ℝ) (hR : 0 ≤ R) :
    radiusSquared
        (VPSP.RadialTwistDissipation.midpointInterpolation Real.pi
          (Real.sqrt R, 0)) =
      midpointRadialAmplitudeSq R ^ 2 := by
  have hsqrt : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR
  let θ : ℝ := Real.pi * (R - 4)
  have hcircle := Real.sin_sq_add_cos_sq θ
  have hhalf := Real.cos_two_mul (θ / 2)
  have htwo : 2 * (θ / 2) = θ := by ring
  rw [htwo] at hhalf
  unfold VPSP.RadialTwistDissipation.midpointInterpolation
    affineRadialTwist radialTwist rotate affineProfile radiusSquared
    midpointRadialAmplitudeSq
  dsimp
  rw [hsqrt]
  norm_num only [zero_pow, add_zero, mul_zero, sub_zero, zero_add]
  change
    ((Real.sqrt R + Real.cos (Real.pi * (R - 4)) * Real.sqrt R) / 2) ^ 2 +
        (Real.sin (Real.pi * (R - 4)) * Real.sqrt R / 2) ^ 2 =
      (Real.sqrt R * |Real.cos (Real.pi * (R - 4) / 2)|) ^ 2
  rw [mul_pow, sq_abs, hsqrt]
  dsimp [θ] at hcircle hhalf
  nlinarith

/-- Coordinate-free version: the exact squared output radius depends only on
the source squared radius through `midpointRadialEnergy`. -/
theorem radiusSquared_midpointInterpolation_pi (x : ℝ × ℝ) :
    radiusSquared (midpointInterpolation Real.pi x) =
      midpointRadialEnergy (radiusSquared x) := by
  let θ : ℝ := Real.pi * (radiusSquared x - 4)
  have hcircle := Real.sin_sq_add_cos_sq θ
  have hhalf := Real.cos_two_mul (θ / 2)
  have htwo : 2 * (θ / 2) = θ := by ring
  rw [htwo] at hhalf
  unfold midpointInterpolation affineRadialTwist radialTwist rotate
    affineProfile midpointRadialEnergy
  change
    ((x.1 + (Real.cos (Real.pi * (radiusSquared x - 4)) * x.1 -
      Real.sin (Real.pi * (radiusSquared x - 4)) * x.2)) / 2) ^ 2 +
      ((x.2 + (Real.sin (Real.pi * (radiusSquared x - 4)) * x.1 +
        Real.cos (Real.pi * (radiusSquared x - 4)) * x.2)) / 2) ^ 2 =
      radiusSquared x *
        Real.cos (Real.pi * (radiusSquared x - 4) / 2) ^ 2
  dsimp [θ] at hcircle hhalf
  unfold radiusSquared at hcircle hhalf ⊢
  nlinarith

theorem continuous_midpointRadialAmplitudeSq :
    Continuous midpointRadialAmplitudeSq := by
  unfold midpointRadialAmplitudeSq
  fun_prop

theorem midpointRadialAmplitudeSq_even_endpoint (n : ℕ) :
    midpointRadialAmplitudeSq (4 + 2 * n) = Real.sqrt (4 + 2 * n) := by
  unfold midpointRadialAmplitudeSq
  have hphase :
      Real.pi * ((4 + 2 * (n : ℝ)) - 4) / 2 = (n : ℝ) * Real.pi := by
    ring
  rw [hphase, Real.cos_nat_mul_pi]
  simp

theorem midpointRadialAmplitudeSq_odd_endpoint (n : ℕ) :
    midpointRadialAmplitudeSq (5 + 2 * n) = 0 := by
  unfold midpointRadialAmplitudeSq
  have hphase :
      Real.pi * ((5 + 2 * (n : ℝ)) - 4) / 2 =
        (n : ℝ) * Real.pi + Real.pi / 2 := by
    ring
  rw [hphase, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]
  simp

/-! ## Rising half-period classification

The complete regular-fiber parameterization needs both halves of every
oscillation period.  The rising half is the clean monotone component: after a
period shift, its energy is `R * sin(s)^2`, with both factors increasing. -/

/-- Phase coordinate on the rising half-period `[3 + 2n, 4 + 2n]`. -/
def midpointRisingPhase (n : ℕ) (R : ℝ) : ℝ :=
  Real.pi * (R - (3 + 2 * n)) / 2

theorem midpointRadialEnergy_eq_risingPhase (n : ℕ) (R : ℝ) :
    midpointRadialEnergy R = R * Real.sin (midpointRisingPhase n R) ^ 2 := by
  unfold midpointRadialEnergy midpointRisingPhase
  have hphase :
      Real.pi * (R - 4) / 2 =
        (Real.pi * (R - (3 + 2 * (n : ℝ))) / 2 - Real.pi / 2) +
          (n : ℝ) * Real.pi := by
    ring
  rw [hphase, Real.cos_add_nat_mul_pi, Real.cos_sub_pi_div_two]
  rw [mul_pow]
  have hsign : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul]
    norm_num
  rw [hsign, one_mul]

/-- The radial energy is strictly increasing on every rising half-period.
Thus a rising band can contain at most one level-one root; this is a genuine
multiplicity statement, not merely a selected-root construction. -/
theorem strictMonoOn_midpointRadialEnergy_rising (n : ℕ) :
    StrictMonoOn midpointRadialEnergy
      (Icc (3 + 2 * n : ℝ) (4 + 2 * n : ℝ)) := by
  intro R hR S hS hRS
  let uR := midpointRisingPhase n R
  let uS := midpointRisingPhase n S
  have huR0 : 0 ≤ uR := by
    dsimp [uR, midpointRisingPhase]
    exact div_nonneg
      (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hR.1)) (by norm_num)
  have huSle : uS ≤ Real.pi / 2 := by
    dsimp [uS, midpointRisingPhase]
    have := hS.2
    nlinarith [Real.pi_pos]
  have huRle : uR ≤ Real.pi / 2 := by
    dsimp [uR, midpointRisingPhase]
    have := hR.2
    nlinarith [Real.pi_pos]
  have huS0 : 0 ≤ uS := by
    dsimp [uS, midpointRisingPhase]
    exact div_nonneg
      (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hS.1)) (by norm_num)
  have huRS : uR < uS := by
    dsimp [uR, uS, midpointRisingPhase]
    nlinarith [Real.pi_pos]
  have hsin : Real.sin uR < Real.sin uS :=
    Real.strictMonoOn_sin
      (by constructor <;> linarith [Real.pi_pos])
      (by constructor <;> linarith [Real.pi_pos]) huRS
  have hsinR : 0 ≤ Real.sin uR :=
    Real.sin_nonneg_of_nonneg_of_le_pi huR0
      (huRle.trans (by linarith [Real.pi_pos]))
  have hsinS : 0 ≤ Real.sin uS :=
    Real.sin_nonneg_of_nonneg_of_le_pi huS0
      (huSle.trans (by linarith [Real.pi_pos]))
  have hRpos : 0 < R := by nlinarith [hR.1]
  rw [midpointRadialEnergy_eq_risingPhase n R,
      midpointRadialEnergy_eq_risingPhase n S]
  have hsin_sq : Real.sin uR ^ 2 < Real.sin uS ^ 2 := by
    nlinarith
  have hfirst : R * Real.sin uR ^ 2 < R * Real.sin uS ^ 2 :=
    mul_lt_mul_of_pos_left hsin_sq hRpos
  have hsecond : R * Real.sin uS ^ 2 ≤ S * Real.sin uS ^ 2 :=
    mul_le_mul_of_nonneg_right hRS.le (sq_nonneg _)
  exact hfirst.trans_le hsecond

/-- Uniform rising-side multiplicity: at most one level-one root in each
half-period. -/
theorem midpointRadialEnergy_rising_root_unique (n : ℕ)
    {R S : ℝ}
    (hR : R ∈ Icc (3 + 2 * n : ℝ) (4 + 2 * n : ℝ))
    (hS : S ∈ Icc (3 + 2 * n : ℝ) (4 + 2 * n : ℝ))
    (hRroot : midpointRadialEnergy R = 1)
    (hSroot : midpointRadialEnergy S = 1) :
    R = S := by
  exact (strictMonoOn_midpointRadialEnergy_rising n).injOn hR hS
    (hRroot.trans hSroot.symm)

theorem continuous_midpointRadialEnergy :
    Continuous midpointRadialEnergy := by
  unfold midpointRadialEnergy
  fun_prop

theorem midpointRadialEnergy_rising_left_endpoint (n : ℕ) :
    midpointRadialEnergy (3 + 2 * n) = 0 := by
  rw [midpointRadialEnergy_eq_risingPhase n]
  simp [midpointRisingPhase]

theorem midpointRadialEnergy_rising_right_endpoint (n : ℕ) :
    midpointRadialEnergy (4 + 2 * n) = 4 + 2 * n := by
  rw [midpointRadialEnergy_eq_risingPhase n]
  have hphase : midpointRisingPhase n (4 + 2 * n) = Real.pi / 2 := by
    unfold midpointRisingPhase
    ring
  rw [hphase, Real.sin_pi_div_two]
  ring

/-- Every rising half-period has a level-one root. -/
theorem exists_midpointRadialEnergy_eq_one_in_rising_band (n : ℕ) :
    ∃ R ∈ Icc (3 + 2 * n : ℝ) (4 + 2 * n : ℝ),
      midpointRadialEnergy R = 1 := by
  let a : ℝ := 3 + 2 * n
  let b : ℝ := 4 + 2 * n
  have hab : a ≤ b := by
    unfold a b
    norm_num
  have hfa : midpointRadialEnergy a ≤ 1 := by
    rw [show a = 3 + 2 * n by rfl,
      midpointRadialEnergy_rising_left_endpoint]
    norm_num
  have hfb : 1 ≤ midpointRadialEnergy b := by
    rw [show b = 4 + 2 * n by rfl,
      midpointRadialEnergy_rising_right_endpoint]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hone : (1 : ℝ) ∈ Icc
      (midpointRadialEnergy a) (midpointRadialEnergy b) := ⟨hfa, hfb⟩
  rcases intermediate_value_Icc hab
      continuous_midpointRadialEnergy.continuousOn hone with
    ⟨R, hR, hvalue⟩
  exact ⟨R, hR, hvalue⟩

/-- The rising half-period has exactly one level-one root.  This discharges
one of the two branch classes needed for the complete remote enumeration. -/
theorem exists_unique_midpointRadialEnergy_eq_one_in_rising_band (n : ℕ) :
    ∃! R : ℝ,
      R ∈ Icc (3 + 2 * n : ℝ) (4 + 2 * n : ℝ) ∧
        midpointRadialEnergy R = 1 := by
  rcases exists_midpointRadialEnergy_eq_one_in_rising_band n with
    ⟨R, hRband, hRroot⟩
  refine ⟨R, ⟨hRband, hRroot⟩, ?_⟩
  intro S hS
  exact midpointRadialEnergy_rising_root_unique n hS.1 hRband hS.2 hRroot

/-- Every oscillation band contains a squared radius with midpoint radial
amplitude exactly one. -/
theorem exists_midpointRadialAmplitudeSq_eq_one_in_band (n : ℕ) :
    ∃ R ∈ Icc (4 + 2 * n : ℝ) (5 + 2 * n : ℝ),
      midpointRadialAmplitudeSq R = 1 := by
  let a : ℝ := 4 + 2 * n
  let b : ℝ := 5 + 2 * n
  have hab : a ≤ b := by
    unfold a b
    norm_num
  have hfa : 1 ≤ midpointRadialAmplitudeSq a := by
    rw [show a = 4 + 2 * n by rfl,
      midpointRadialAmplitudeSq_even_endpoint]
    rw [Real.one_le_sqrt]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hfb : midpointRadialAmplitudeSq b ≤ 1 := by
    rw [show b = 5 + 2 * n by rfl,
      midpointRadialAmplitudeSq_odd_endpoint]
    norm_num
  have hone : (1 : ℝ) ∈ Icc
      (midpointRadialAmplitudeSq b) (midpointRadialAmplitudeSq a) :=
    ⟨hfb, hfa⟩
  rcases intermediate_value_Icc' hab
      continuous_midpointRadialAmplitudeSq.continuousOn hone with
    ⟨R, hR, hvalue⟩
  exact ⟨R, hR, hvalue⟩

/-! ## Descending half-period classification

The descending energy itself is not monotone from the left endpoint: it first
rises above its endpoint value.  We therefore classify the level set through
the tangent residual `tan(s)^2 - (R - 1)`.  Once a root has been reached this
residual has strictly positive derivative, which rules out a second root in
the same half-period. -/

/-- Phase coordinate on `[4 + 2n, 5 + 2n]`. -/
def midpointDescendingPhase (n : ℕ) (R : ℝ) : ℝ :=
  (R - (4 + 2 * n)) * (Real.pi / 2)

/-- Tangent form of the descending level-one equation. -/
def midpointDescendingResidual (n : ℕ) (R : ℝ) : ℝ :=
  Real.tan (midpointDescendingPhase n R) ^ 2 - (R - 1)

theorem midpointDescendingPhase_mono {n : ℕ} {R S : ℝ} (hRS : R ≤ S) :
    midpointDescendingPhase n R ≤ midpointDescendingPhase n S := by
  unfold midpointDescendingPhase
  exact mul_le_mul_of_nonneg_right (sub_le_sub_right hRS _) (by positivity)

theorem midpointDescendingPhase_strictMono
    {n : ℕ} {R S : ℝ} (hRS : R < S) :
    midpointDescendingPhase n R < midpointDescendingPhase n S := by
  unfold midpointDescendingPhase
  exact mul_lt_mul_of_pos_right (sub_lt_sub_right hRS _) (by positivity)

theorem midpointDescendingPhase_mem {n : ℕ} {R : ℝ}
    (hR : R ∈ Icc (4 + 2 * n : ℝ) (5 + 2 * n : ℝ)) :
    midpointDescendingPhase n R ∈ Icc 0 (Real.pi / 2) := by
  constructor
  · unfold midpointDescendingPhase
    exact mul_nonneg (sub_nonneg.mpr hR.1) (by positivity)
  · unfold midpointDescendingPhase
    nlinarith [Real.pi_pos, hR.2]

theorem midpointRadialEnergy_eq_descendingPhase (n : ℕ) (R : ℝ) :
    midpointRadialEnergy R =
      R * Real.cos (midpointDescendingPhase n R) ^ 2 := by
  unfold midpointRadialEnergy midpointDescendingPhase
  have hphase :
      Real.pi * (R - 4) / 2 =
        (R - (4 + 2 * (n : ℝ))) * (Real.pi / 2) +
          (n : ℝ) * Real.pi := by
    ring
  rw [hphase, Real.cos_add_nat_mul_pi, mul_pow]
  have hsign : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul]
    norm_num
  rw [hsign, one_mul]

theorem midpointDescendingPhase_mem_Ioo_of_energy_eq_one
    {n : ℕ} {R : ℝ}
    (hR : R ∈ Icc (4 + 2 * n : ℝ) (5 + 2 * n : ℝ))
    (hroot : midpointRadialEnergy R = 1) :
    midpointDescendingPhase n R ∈ Ioo 0 (Real.pi / 2) := by
  have hp := midpointDescendingPhase_mem hR
  constructor
  · apply lt_of_le_of_ne hp.1
    intro hz
    rw [midpointRadialEnergy_eq_descendingPhase n, ← hz,
      Real.cos_zero] at hroot
    nlinarith [hR.1]
  · apply lt_of_le_of_ne hp.2
    intro hz
    rw [midpointRadialEnergy_eq_descendingPhase n, hz,
      Real.cos_pi_div_two] at hroot
    norm_num at hroot

theorem midpointDescendingResidual_eq_zero_of_energy_eq_one
    {n : ℕ} {R : ℝ}
    (hR : R ∈ Icc (4 + 2 * n : ℝ) (5 + 2 * n : ℝ))
    (hroot : midpointRadialEnergy R = 1) :
    midpointDescendingResidual n R = 0 := by
  have hp := midpointDescendingPhase_mem_Ioo_of_energy_eq_one hR hroot
  have hcospos := Real.cos_pos_of_mem_Ioo
    ⟨(by linarith [Real.pi_pos, hp.1]), hp.2⟩
  have hcircle := Real.sin_sq_add_cos_sq (midpointDescendingPhase n R)
  rw [midpointRadialEnergy_eq_descendingPhase n] at hroot
  unfold midpointDescendingResidual
  rw [Real.tan_eq_sin_div_cos]
  field_simp
  nlinarith

theorem hasDerivAt_midpointDescendingPhase (n : ℕ) (R : ℝ) :
    HasDerivAt (midpointDescendingPhase n) (Real.pi / 2) R := by
  have h := ((hasDerivAt_id R).sub_const
    (4 + 2 * (n : ℝ))).mul_const (Real.pi / 2)
  have heq : midpointDescendingPhase n =ᶠ[𝓝 R]
      (fun y : ℝ => (y - (4 + 2 * (n : ℝ))) * (Real.pi / 2)) :=
    Filter.Eventually.of_forall (fun _ => rfl)
  have h' := h.congr_of_eventuallyEq heq
  simpa only [one_mul] using h'

theorem hasDerivAt_midpointDescendingResidual
    {n : ℕ} {R : ℝ}
    (hcos : Real.cos (midpointDescendingPhase n R) ≠ 0) :
    HasDerivAt (midpointDescendingResidual n)
      (2 * Real.tan (midpointDescendingPhase n R) *
        (1 / Real.cos (midpointDescendingPhase n R) ^ 2 *
          (Real.pi / 2)) - 1) R := by
  have htan := (Real.hasDerivAt_tan hcos).comp R
    (hasDerivAt_midpointDescendingPhase n R)
  have hraw := htan.pow 2 |>.sub ((hasDerivAt_id R).sub_const 1)
  have hraw' : HasDerivAt
      ((Real.tan ∘ midpointDescendingPhase n) ^ 2 - fun x : ℝ => x - 1)
      (2 * Real.tan (midpointDescendingPhase n R) *
        (1 / Real.cos (midpointDescendingPhase n R) ^ 2 *
          (Real.pi / 2)) - 1) R := by
    simpa only [Function.comp_apply, id_eq, one_mul, Nat.cast_ofNat,
      Nat.reduceSub, pow_one] using hraw
  have heq : midpointDescendingResidual n =ᶠ[𝓝 R]
      ((Real.tan ∘ midpointDescendingPhase n) ^ 2 - fun x : ℝ => x - 1) :=
    Filter.Eventually.of_forall (fun _ => rfl)
  exact hraw'.congr_of_eventuallyEq heq

/-- Uniform descending-side multiplicity: at most one level-one root in each
half-period. -/
theorem midpointRadialEnergy_descending_root_unique (n : ℕ)
    {R S : ℝ}
    (hR : R ∈ Icc (4 + 2 * n : ℝ) (5 + 2 * n : ℝ))
    (hS : S ∈ Icc (4 + 2 * n : ℝ) (5 + 2 * n : ℝ))
    (hRroot : midpointRadialEnergy R = 1)
    (hSroot : midpointRadialEnergy S = 1) : R = S := by
  have impossible {A B : ℝ}
      (hA : A ∈ Icc (4 + 2 * n : ℝ) (5 + 2 * n : ℝ))
      (hB : B ∈ Icc (4 + 2 * n : ℝ) (5 + 2 * n : ℝ))
      (hAroot : midpointRadialEnergy A = 1)
      (hBroot : midpointRadialEnergy B = 1)
      (hAB : A < B) : False := by
    have hpA := midpointDescendingPhase_mem_Ioo_of_energy_eq_one hA hAroot
    have hpB := midpointDescendingPhase_mem_Ioo_of_energy_eq_one hB hBroot
    have htanApos := Real.tan_pos_of_pos_of_lt_pi_div_two hpA.1 hpA.2
    have hresA := midpointDescendingResidual_eq_zero_of_energy_eq_one hA hAroot
    have hresB := midpointDescendingResidual_eq_zero_of_energy_eq_one hB hBroot
    have htanA_sq : Real.tan (midpointDescendingPhase n A) ^ 2 = A - 1 := by
      unfold midpointDescendingResidual at hresA
      linarith
    have htanA_one : 1 < Real.tan (midpointDescendingPhase n A) := by
      nlinarith [hA.1]
    have hcontinuous : ContinuousOn (midpointDescendingResidual n) (Icc A B) := by
      intro X hX
      have hXband : X ∈ Icc (4 + 2 * n : ℝ) (5 + 2 * n : ℝ) :=
        ⟨hA.1.trans hX.1, hX.2.trans hB.2⟩
      have hpX := midpointDescendingPhase_mem hXband
      have hphase_le : midpointDescendingPhase n X ≤ midpointDescendingPhase n B :=
        midpointDescendingPhase_mono hX.2
      have hpXlt : midpointDescendingPhase n X < Real.pi / 2 :=
        hphase_le.trans_lt hpB.2
      have hcospos := Real.cos_pos_of_mem_Ioo
        ⟨(by linarith [Real.pi_pos, hpX.1]), hpXlt⟩
      exact (hasDerivAt_midpointDescendingResidual
        hcospos.ne').continuousAt.continuousWithinAt
    have hmono : StrictMonoOn (midpointDescendingResidual n) (Icc A B) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc A B) hcontinuous
      intro X hX
      rw [interior_Icc] at hX
      have hXband : X ∈ Icc (4 + 2 * n : ℝ) (5 + 2 * n : ℝ) :=
        ⟨hA.1.trans hX.1.le, hX.2.le.trans hB.2⟩
      have hpX := midpointDescendingPhase_mem hXband
      have hphase_lt : midpointDescendingPhase n X < midpointDescendingPhase n B :=
        midpointDescendingPhase_strictMono hX.2
      have hpXlt : midpointDescendingPhase n X < Real.pi / 2 :=
        hphase_lt.trans hpB.2
      have hcospos := Real.cos_pos_of_mem_Ioo
        ⟨(by linarith [Real.pi_pos, hpX.1]), hpXlt⟩
      rw [(hasDerivAt_midpointDescendingResidual hcospos.ne').deriv]
      have hphase_ge : midpointDescendingPhase n A ≤ midpointDescendingPhase n X :=
        midpointDescendingPhase_mono hX.1.le
      have htan_ge : Real.tan (midpointDescendingPhase n A) ≤
          Real.tan (midpointDescendingPhase n X) :=
        Real.strictMonoOn_tan.monotoneOn
          ⟨(by linarith [Real.pi_pos, hpA.1]), hpA.2⟩
          ⟨(by linarith [Real.pi_pos, hpX.1]), hpXlt⟩ hphase_ge
      have htanX : 1 < Real.tan (midpointDescendingPhase n X) :=
        htanA_one.trans_le htan_ge
      have hcos_sq_pos : 0 < Real.cos (midpointDescendingPhase n X) ^ 2 :=
        sq_pos_of_pos hcospos
      have hcircle := Real.sin_sq_add_cos_sq (midpointDescendingPhase n X)
      have hcos_sq_le : Real.cos (midpointDescendingPhase n X) ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg (Real.sin (midpointDescendingPhase n X))]
      have hnum : Real.cos (midpointDescendingPhase n X) ^ 2 <
          Real.pi * Real.tan (midpointDescendingPhase n X) := by
        nlinarith [Real.pi_gt_three]
      have hsimplify :
          2 * Real.tan (midpointDescendingPhase n X) *
              (1 / Real.cos (midpointDescendingPhase n X) ^ 2 *
                (Real.pi / 2)) - 1 =
            Real.pi * Real.tan (midpointDescendingPhase n X) /
              Real.cos (midpointDescendingPhase n X) ^ 2 - 1 := by
        field_simp
      rw [hsimplify, sub_pos, one_lt_div hcos_sq_pos]
      exact hnum
    have hstrict := hmono ⟨le_rfl, hAB.le⟩ ⟨hAB.le, le_rfl⟩ hAB
    rw [hresA, hresB] at hstrict
    exact lt_irrefl 0 hstrict
  by_contra hne
  rcases lt_or_gt_of_ne hne with hRS | hSR
  · exact impossible hR hS hRroot hSroot hRS
  · exact impossible hS hR hSroot hRroot hSR

/-- The descending half-period has exactly one level-one energy root. -/
theorem exists_unique_midpointRadialEnergy_eq_one_in_descending_band (n : ℕ) :
    ∃! R : ℝ,
      R ∈ Icc (4 + 2 * n : ℝ) (5 + 2 * n : ℝ) ∧
        midpointRadialEnergy R = 1 := by
  rcases exists_midpointRadialAmplitudeSq_eq_one_in_band n with
    ⟨R, hRband, hRamplitude⟩
  have hRnonneg : 0 ≤ R := by linarith [hRband.1]
  have hRenergy : midpointRadialEnergy R = 1 := by
    have hsquare := midpointRadialAmplitudeSq_sq_eq_energy hRnonneg
    rw [hRamplitude] at hsquare
    norm_num at hsquare ⊢
    exact hsquare.symm
  refine ⟨R, ⟨hRband, hRenergy⟩, ?_⟩
  intro S hS
  exact midpointRadialEnergy_descending_root_unique n hS.1 hRband hS.2 hRenergy

/-- Canonical rising root in full period `n`. -/
def midpointRisingRadialRoot (n : ℕ) : ℝ :=
  Classical.choose (exists_unique_midpointRadialEnergy_eq_one_in_rising_band n)

/-- Canonical descending root in full period `n`. -/
def midpointDescendingRadialRoot (n : ℕ) : ℝ :=
  Classical.choose (exists_unique_midpointRadialEnergy_eq_one_in_descending_band n)

theorem midpointRisingRadialRoot_spec (n : ℕ) :
    midpointRisingRadialRoot n ∈
        Icc (3 + 2 * n : ℝ) (4 + 2 * n : ℝ) ∧
      midpointRadialEnergy (midpointRisingRadialRoot n) = 1 :=
  (Classical.choose_spec
    (exists_unique_midpointRadialEnergy_eq_one_in_rising_band n)).1

theorem midpointDescendingRadialRoot_spec (n : ℕ) :
    midpointDescendingRadialRoot n ∈
        Icc (4 + 2 * n : ℝ) (5 + 2 * n : ℝ) ∧
      midpointRadialEnergy (midpointDescendingRadialRoot n) = 1 :=
  (Classical.choose_spec
    (exists_unique_midpointRadialEnergy_eq_one_in_descending_band n)).1

/-- Every level-one radial root in a full remote period is one of the two
canonical half-period roots. -/
theorem midpointRadialEnergy_full_period_classification (n : ℕ)
    {R : ℝ} (hR : R ∈ Icc (3 + 2 * n : ℝ) (5 + 2 * n : ℝ))
    (hroot : midpointRadialEnergy R = 1) :
    R = midpointRisingRadialRoot n ∨
      R = midpointDescendingRadialRoot n := by
  rcases le_total R (4 + 2 * (n : ℝ)) with hleft | hright
  · left
    exact midpointRadialEnergy_rising_root_unique n
      ⟨hR.1, hleft⟩ (midpointRisingRadialRoot_spec n).1
      hroot (midpointRisingRadialRoot_spec n).2
  · right
    exact midpointRadialEnergy_descending_root_unique n
      ⟨hright, hR.2⟩ (midpointDescendingRadialRoot_spec n).1
      hroot (midpointDescendingRadialRoot_spec n).2

/-- Uniform multiplicity bound: every full period contains at most two scalar
roots. -/
theorem midpointRadialEnergy_full_period_ncard_le_two (n : ℕ) :
    {R : ℝ | R ∈ Icc (3 + 2 * n : ℝ) (5 + 2 * n : ℝ) ∧
      midpointRadialEnergy R = 1}.ncard ≤ 2 := by
  have hsubset :
      {R : ℝ | R ∈ Icc (3 + 2 * n : ℝ) (5 + 2 * n : ℝ) ∧
        midpointRadialEnergy R = 1} ⊆
        {midpointRisingRadialRoot n, midpointDescendingRadialRoot n} := by
    intro R hR
    rcases midpointRadialEnergy_full_period_classification n hR.1 hR.2 with h | h
    · simp [h]
    · simp [h]
  have hpair := Set.ncard_insert_le (midpointRisingRadialRoot n)
    ({midpointDescendingRadialRoot n} : Set ℝ)
  exact (Set.ncard_le_ncard hsubset (Set.toFinite _)).trans (by
    simpa using hpair)

/-- Choosing one root from each of the first `N` disjoint oscillation bands
produces `N` pairwise distinct radial solutions. -/
theorem exists_injective_midpointRadialAmplitudeSq_roots (N : ℕ) :
    ∃ roots : Fin N → ℝ,
      Function.Injective roots ∧
      ∀ i : Fin N, roots i ∈ Icc (4 + 2 * (i : ℕ) : ℝ)
          (5 + 2 * (i : ℕ) : ℝ) ∧
        midpointRadialAmplitudeSq (roots i) = 1 := by
  classical
  choose roots hroots using
    fun i : Fin N => exists_midpointRadialAmplitudeSq_eq_one_in_band (i : ℕ)
  refine ⟨roots, ?_, hroots⟩
  intro i j hij
  apply Fin.ext
  apply le_antisymm
  · apply Nat.le_of_not_gt
    intro hji
    have hgap : (5 + 2 * (j : ℕ) : ℝ) < 4 + 2 * (i : ℕ) := by
      exact_mod_cast (show 5 + 2 * (j : ℕ) < 4 + 2 * (i : ℕ) by omega)
    have hjUpper := (hroots j).1.2
    have hiLower := (hroots i).1.1
    rw [hij] at hiLower
    linarith
  · apply Nat.le_of_not_gt
    intro hijNat
    have hgap : (5 + 2 * (i : ℕ) : ℝ) < 4 + 2 * (j : ℕ) := by
      exact_mod_cast (show 5 + 2 * (i : ℕ) < 4 + 2 * (j : ℕ) by omega)
    have hiUpper := (hroots i).1.2
    have hjLower := (hroots j).1.1
    rw [hij] at hiUpper
    linarith

/-- At the midpoint with `κ = π`, the planar Jacobian determinant is the
derivative, in squared-radius coordinates, of the squared radial output
amplitude.  The formula is stated pointwise so it also applies after the
angular lift. -/
theorem midpoint_pi_jacobian_det_eq_radial_expression (x : ℝ × ℝ) :
    (straightInterpolationDerivative Real.pi (1 / 2 : ℝ) x).det =
      Real.cos (Real.pi * (radiusSquared x - 4) / 2) ^ 2 -
        Real.pi * radiusSquared x / 2 *
          Real.sin (Real.pi * (radiusSquared x - 4)) := by
  rw [straightInterpolationDerivative_det]
  unfold affineJacobianTrace affineProfile
  dsimp
  have hphase :
      Real.pi * (radiusSquared x - 4) =
        2 * (Real.pi * (radiusSquared x - 4) / 2) := by
    ring
  rw [hphase, Real.cos_two_mul]
  ring_nf

/-- No level-one radial solution is critical, including the finite
low-radius prefix.  A hypothetical critical root first forces
`π² R² (R-1)=1`, hence `R<10/9`; periodicity and monotonicity of cosine then
force its energy below one, a contradiction. -/
theorem midpoint_pi_jacobian_det_ne_zero_of_energy_eq_one
    {R : ℝ} (hRnonneg : 0 ≤ R) (henergy : midpointRadialEnergy R = 1)
    {x : ℝ × ℝ} (hx : radiusSquared x = R) :
    (straightInterpolationDerivative Real.pi (1 / 2 : ℝ) x).det ≠ 0 := by
  let u : ℝ := Real.pi * (R - 4) / 2
  have hlevel : R * Real.cos u ^ 2 = 1 := by
    simpa [midpointRadialEnergy, u] using henergy
  have hcos_nonneg : 0 ≤ Real.cos u ^ 2 := sq_nonneg _
  have hcircle := Real.sin_sq_add_cos_sq u
  have hcos_le_one : Real.cos u ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (Real.sin u)]
  have hRpos : 0 < R := by
    by_contra hnot
    have : R = 0 := le_antisymm (le_of_not_gt hnot) hRnonneg
    rw [this] at hlevel
    norm_num at hlevel
  have hRge_one : 1 ≤ R := by
    nlinarith [mul_le_mul_of_nonneg_left hcos_le_one hRnonneg]
  intro hcritical
  have hsin_double :
      Real.sin (Real.pi * (R - 4)) ^ 2 =
        4 * Real.cos u ^ 2 * (1 - Real.cos u ^ 2) := by
    have hphase : Real.pi * (R - 4) = 2 * u := by
      dsimp [u]
      ring
    rw [hphase, Real.sin_two_mul]
    nlinarith
  have hR_sq_cos : R ^ 2 * Real.cos u ^ 2 = R := by
    calc
      R ^ 2 * Real.cos u ^ 2 = R * (R * Real.cos u ^ 2) := by ring
      _ = R := by rw [hlevel]; ring
  have hR_sq_cos_sq : R ^ 2 * (Real.cos u ^ 2) ^ 2 = 1 := by
    calc
      R ^ 2 * (Real.cos u ^ 2) ^ 2 =
          (R * Real.cos u ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hlevel]; norm_num
  let b : ℝ := Real.pi * R / 2 * Real.sin (Real.pi * (R - 4))
  have hb_sq : b ^ 2 = Real.pi ^ 2 * (R - 1) := by
    dsimp [b]
    calc
      (Real.pi * R / 2 * Real.sin (Real.pi * (R - 4))) ^ 2 =
          Real.pi ^ 2 * R ^ 2 / 4 *
            Real.sin (Real.pi * (R - 4)) ^ 2 := by ring
      _ = Real.pi ^ 2 * R ^ 2 / 4 *
          (4 * Real.cos u ^ 2 * (1 - Real.cos u ^ 2)) := by
        rw [hsin_double]
      _ = Real.pi ^ 2 *
          (R ^ 2 * Real.cos u ^ 2 -
            R ^ 2 * (Real.cos u ^ 2) ^ 2) := by ring
      _ = Real.pi ^ 2 * (R - 1) := by
        rw [hR_sq_cos, hR_sq_cos_sq]
  have hb_eq : b = Real.cos u ^ 2 := by
    rw [midpoint_pi_jacobian_det_eq_radial_expression, hx] at hcritical
    change Real.cos u ^ 2 - b = 0 at hcritical
    linarith
  have hcritical_equation : Real.pi ^ 2 * R ^ 2 * (R - 1) = 1 := by
    calc
      Real.pi ^ 2 * R ^ 2 * (R - 1) = R ^ 2 * b ^ 2 := by
        rw [hb_sq]
        ring
      _ = R ^ 2 * (Real.cos u ^ 2) ^ 2 := by rw [hb_eq]
      _ = 1 := hR_sq_cos_sq
  have hRlt : R < 10 / 9 := by
    by_contra hnot
    have hRlower : (10 / 9 : ℝ) ≤ R := le_of_not_gt hnot
    have hdelta : (1 / 9 : ℝ) ≤ R - 1 := by linarith
    have hRsq : 1 ≤ R ^ 2 := by nlinarith
    have hpiSq : 9 < Real.pi ^ 2 := by
      nlinarith [Real.pi_gt_three, Real.pi_pos]
    have hpi_growth : Real.pi ^ 2 ≤ Real.pi ^ 2 * R ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left hRsq (sq_nonneg Real.pi)
    have hfactor : 9 < Real.pi ^ 2 * R ^ 2 := hpiSq.trans_le hpi_growth
    have hdelta_pos : 0 < R - 1 := by linarith
    have hprod : 1 < Real.pi ^ 2 * R ^ 2 * (R - 1) := by
      calc
        1 = 9 * (1 / 9 : ℝ) := by norm_num
        _ ≤ 9 * (R - 1) := mul_le_mul_of_nonneg_left hdelta (by norm_num)
        _ < (Real.pi ^ 2 * R ^ 2) * (R - 1) :=
          mul_lt_mul_of_pos_right hfactor hdelta_pos
    linarith
  let a : ℝ := Real.pi * R / 2
  have ha_lower : Real.pi / 2 ≤ a := by
    have hmul := mul_le_mul_of_nonneg_left hRge_one Real.pi_pos.le
    dsimp [a]
    nlinarith
  have ha_upper : a ≤ 2 * Real.pi / 3 := by
    have hmul := mul_lt_mul_of_pos_left hRlt Real.pi_pos
    dsimp [a]
    nlinarith [Real.pi_pos]
  have ha_mem : a ∈ Icc 0 Real.pi := by
    constructor
    · exact (by linarith [Real.pi_pos, ha_lower])
    · exact ha_upper.trans (by nlinarith [Real.pi_pos])
  have hhalf_mem : Real.pi / 2 ∈ Icc 0 Real.pi := by
    constructor <;> linarith [Real.pi_pos]
  have hthird_mem : 2 * Real.pi / 3 ∈ Icc 0 Real.pi := by
    constructor <;> nlinarith [Real.pi_pos]
  have hcos_nonpos : Real.cos a ≤ 0 := by
    have hanti := Real.antitoneOn_cos hhalf_mem ha_mem ha_lower
    simpa using hanti
  have hcos_lower : -(1 / 2 : ℝ) ≤ Real.cos a := by
    have hanti := Real.antitoneOn_cos ha_mem hthird_mem ha_upper
    have htwo_thirds : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      have harg : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [htwo_thirds] at hanti
    exact hanti
  have hcos_sq_quarter : Real.cos a ^ 2 ≤ 1 / 4 := by
    nlinarith
  have hphase_periodic : Real.cos u = Real.cos a := by
    have hu : u = a - 2 * Real.pi := by
      dsimp [u, a]
      ring
    rw [hu, Real.cos_sub_two_pi]
  have hcos_sq_pos : 0 < Real.cos a ^ 2 := by
    rw [← hphase_periodic]
    by_contra hnot
    have hz : Real.cos u ^ 2 = 0 := le_antisymm (le_of_not_gt hnot) hcos_nonneg
    rw [hz] at hlevel
    norm_num at hlevel
  have henergy_lt : R * Real.cos a ^ 2 < 1 := by
    calc
      R * Real.cos a ^ 2 < (10 / 9 : ℝ) * Real.cos a ^ 2 :=
        mul_lt_mul_of_pos_right hRlt hcos_sq_pos
      _ ≤ (10 / 9 : ℝ) * (1 / 4) :=
        mul_le_mul_of_nonneg_left hcos_sq_quarter (by norm_num)
      _ < 1 := by norm_num
  rw [hphase_periodic] at hlevel
  linarith

/-- A level-one radial root of squared radius at least four is uniformly
transverse: the absolute midpoint Jacobian determinant is greater than one.
The proof uses only double-angle identities and `π > 3`; no regular-value
theorem is invoked.  In particular, this rules out a hidden near-critical
subsequence along the remote selected branches. -/
theorem one_lt_abs_midpoint_pi_jacobian_det_of_amplitude_eq_one
    {R : ℝ} (hR : 4 ≤ R) (hamplitude : midpointRadialAmplitudeSq R = 1)
    {x : ℝ × ℝ} (hx : radiusSquared x = R) :
    1 < |(straightInterpolationDerivative Real.pi (1 / 2 : ℝ) x).det| := by
  have hR_nonneg : 0 ≤ R := by linarith
  let u : ℝ := Real.pi * (R - 4) / 2
  have hamplitude_sq := congrArg (fun y : ℝ => y ^ 2) hamplitude
  have hlevel : R * Real.cos u ^ 2 = 1 := by
    unfold midpointRadialAmplitudeSq at hamplitude_sq
    rw [mul_pow, sq_abs, Real.sq_sqrt hR_nonneg] at hamplitude_sq
    simpa [u] using hamplitude_sq
  have hcircle := Real.sin_sq_add_cos_sq u
  have hsin_double :
      Real.sin (Real.pi * (R - 4)) ^ 2 =
        4 * Real.cos u ^ 2 * (1 - Real.cos u ^ 2) := by
    have hphase : Real.pi * (R - 4) = 2 * u := by
      dsimp [u]
      ring
    rw [hphase, Real.sin_two_mul]
    nlinarith
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hcos_nonneg : 0 ≤ Real.cos u ^ 2 := sq_nonneg _
  have hsin_nonneg : 0 ≤ Real.sin u ^ 2 := sq_nonneg _
  have hcos_le_one : Real.cos u ^ 2 ≤ 1 := by nlinarith
  have hR_sq_cos : R ^ 2 * Real.cos u ^ 2 = R := by
    calc
      R ^ 2 * Real.cos u ^ 2 = R * (R * Real.cos u ^ 2) := by ring
      _ = R := by rw [hlevel]; ring
  have hR_sq_cos_sq : R ^ 2 * (Real.cos u ^ 2) ^ 2 = 1 := by
    calc
      R ^ 2 * (Real.cos u ^ 2) ^ 2 =
          (R * Real.cos u ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hlevel]; norm_num
  have hoscillatory_sq :
      (Real.pi * R / 2 * Real.sin (Real.pi * (R - 4))) ^ 2 =
        Real.pi ^ 2 * (R - 1) := by
    calc
      (Real.pi * R / 2 * Real.sin (Real.pi * (R - 4))) ^ 2 =
          Real.pi ^ 2 * R ^ 2 / 4 *
            Real.sin (Real.pi * (R - 4)) ^ 2 := by ring
      _ = Real.pi ^ 2 * R ^ 2 / 4 *
          (4 * Real.cos u ^ 2 * (1 - Real.cos u ^ 2)) := by
        rw [hsin_double]
      _ = Real.pi ^ 2 *
          (R ^ 2 * Real.cos u ^ 2 -
            R ^ 2 * (Real.cos u ^ 2) ^ 2) := by ring
      _ = Real.pi ^ 2 * (R - 1) := by
        rw [hR_sq_cos, hR_sq_cos_sq]
  have hpi_sq : 9 < Real.pi ^ 2 := by
    nlinarith [Real.pi_pos]
  have hlarge_oscillatory :
      27 < (Real.pi * R / 2 * Real.sin (Real.pi * (R - 4))) ^ 2 := by
    rw [hoscillatory_sq]
    nlinarith
  have hcos_le_quarter : Real.cos u ^ 2 ≤ 1 / 4 := by
    have hproduct : 0 ≤ (R - 4) * Real.cos u ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hR) hcos_nonneg
    nlinarith
  rw [midpoint_pi_jacobian_det_eq_radial_expression, hx]
  change 1 < |Real.cos u ^ 2 -
    Real.pi * R / 2 * Real.sin (Real.pi * (R - 4))|
  by_contra hnot
  have hdet_abs_le :
      |Real.cos u ^ 2 -
        Real.pi * R / 2 * Real.sin (Real.pi * (R - 4))| ≤ 1 :=
    le_of_not_gt hnot
  let b := Real.pi * R / 2 * Real.sin (Real.pi * (R - 4))
  have hb_abs_le : |b| ≤ 5 / 4 := by
    calc
      |b| = |Real.cos u ^ 2 - (Real.cos u ^ 2 - b)| := by
        congr 1
        ring
      _ ≤ |Real.cos u ^ 2| + |Real.cos u ^ 2 - b| := abs_sub _ _
      _ ≤ 1 / 4 + 1 := by
        gcongr
        simpa [abs_of_nonneg hcos_nonneg] using hcos_le_quarter
      _ = 5 / 4 := by ring
  have hb_abs_nonneg : 0 ≤ |b| := abs_nonneg _
  have hb_sq_le : b ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
    rw [← sq_abs]
    nlinarith
  dsimp [b] at hb_sq_le
  nlinarith

/-- The uniform lower bound immediately implies pointwise noncriticality. -/
theorem midpoint_pi_jacobian_det_ne_zero_of_amplitude_eq_one
    {R : ℝ} (hR : 4 ≤ R) (hamplitude : midpointRadialAmplitudeSq R = 1)
    {x : ℝ × ℝ} (hx : radiusSquared x = R) :
    (straightInterpolationDerivative Real.pi (1 / 2 : ℝ) x).det ≠ 0 :=
  abs_pos.mp (zero_lt_one.trans
    (one_lt_abs_midpoint_pi_jacobian_det_of_amplitude_eq_one
      hR hamplitude hx))

theorem midpointPiFiber_energy_eq_one
    {x : ℝ × ℝ} (hx : x ∈ midpointPiFiber) :
    midpointRadialEnergy (radiusSquared x) = 1 := by
  have hmidpoint : midpointInterpolation Real.pi x = (1, 0) := by
    rw [← straightInterpolation_half_eq_midpointInterpolation]
    exact hx
  have hradius := congrArg radiusSquared hmidpoint
  rw [radiusSquared_midpointInterpolation_pi] at hradius
  simpa [radiusSquared] using hradius

/-- The angular lift of a scalar radial root is unique for the fixed nonzero
target: two fiber points with the same squared radius are equal. -/
theorem midpointPiFiber_eq_of_radiusSquared_eq
    {x y : ℝ × ℝ} (hx : x ∈ midpointPiFiber) (hy : y ∈ midpointPiFiber)
    (hradius : radiusSquared x = radiusSquared y) : x = y := by
  let R := radiusSquared x
  let θ := Real.pi * (R - 4)
  let u := θ / 2
  have henergy := midpointPiFiber_energy_eq_one hx
  have hlevel : R * Real.cos u ^ 2 = 1 := by
    simpa [midpointRadialEnergy, R, θ, u] using henergy
  have hcos_sq_pos : 0 < Real.cos u ^ 2 := by
    have hnonneg := sq_nonneg (Real.cos u)
    by_contra hnot
    have hz : Real.cos u ^ 2 = 0 := le_antisymm (le_of_not_gt hnot) hnonneg
    rw [hz] at hlevel
    norm_num at hlevel
  have hdouble := Real.cos_two_mul u
  have htwo : 2 * u = θ := by
    dsimp [u]
    ring
  rw [htwo] at hdouble
  have hcoeff : 0 < 1 + Real.cos θ := by
    nlinarith
  have hm : midpointInterpolation Real.pi x = midpointInterpolation Real.pi y := by
    rw [← straightInterpolation_half_eq_midpointInterpolation,
      ← straightInterpolation_half_eq_midpointInterpolation]
    exact hx.trans hy.symm
  have hfirst := congrArg Prod.fst hm
  have hsecond := congrArg Prod.snd hm
  unfold midpointInterpolation affineRadialTwist radialTwist at hfirst hsecond
  simp [rotate, affineProfile, hradius] at hfirst hsecond
  have htheta : Real.pi * (radiusSquared y - 4) = θ := by
    dsimp [θ, R]
    rw [← hradius]
  rw [htheta] at hfirst hsecond
  have hmatrix_pos :
      0 < (1 + Real.cos θ) ^ 2 + Real.sin θ ^ 2 := by
    positivity
  apply Prod.ext
  ·
    have hxprod :
        ((1 + Real.cos θ) ^ 2 + Real.sin θ ^ 2) * (x.1 - y.1) = 0 := by
      linear_combination
        (1 + Real.cos θ) * hfirst + Real.sin θ * hsecond
    rcases mul_eq_zero.mp hxprod with hbad | hgood
    · exact (hmatrix_pos.ne' hbad).elim
    · exact sub_eq_zero.mp hgood
  ·
    have hyprod :
        ((1 + Real.cos θ) ^ 2 + Real.sin θ ^ 2) * (x.2 - y.2) = 0 := by
      linear_combination
        (-Real.sin θ) * hfirst + (1 + Real.cos θ) * hsecond
    rcases mul_eq_zero.mp hyprod with hbad | hgood
    · exact (hmatrix_pos.ne' hbad).elim
    · exact sub_eq_zero.mp hgood

/-- Every nonnegative level-one radial root lifts to exactly one fixed-target
vector preimage. -/
theorem exists_unique_midpointPiFiber_of_radial_root
    {R : ℝ} (hR : 0 ≤ R) (henergy : midpointRadialEnergy R = 1) :
    ∃! x : ℝ × ℝ, x ∈ midpointPiFiber ∧ radiusSquared x = R := by
  let axis : ℝ × ℝ := (Real.sqrt R, 0)
  have haxis_radius : radiusSquared axis = R := by
    unfold axis radiusSquared
    dsimp
    rw [Real.sq_sqrt hR]
    norm_num
  have houtput_radius :
      radiusSquared (midpointInterpolation Real.pi axis) =
        radiusSquared ((1, 0) : ℝ × ℝ) := by
    unfold axis
    rw [radiusSquared_midpointInterpolation_pi_axis R hR,
      midpointRadialAmplitudeSq_sq_eq_energy hR, henergy]
    norm_num [radiusSquared]
  rcases exists_rotate_eq_of_radiusSquared_eq houtput_radius with ⟨φ, hφ⟩
  let x := rotate φ axis
  have hxhit : x ∈ midpointPiFiber := by
    change straightInterpolation Real.pi (1 / 2 : ℝ) x = (1, 0)
    rw [straightInterpolation_half_eq_midpointInterpolation]
    dsimp [x]
    rw [midpointInterpolation_rotate]
    exact hφ
  have hxradius : radiusSquared x = R := by
    dsimp [x]
    rw [radiusSquared_rotate, haxis_radius]
  refine ⟨x, ⟨hxhit, hxradius⟩, ?_⟩
  intro y hy
  exact midpointPiFiber_eq_of_radiusSquared_eq hy.1 hxhit
    (hy.2.trans hxradius.symm)

def midpointRegularPreimageOfRadialRoot
    (R : ℝ) (hR : 0 ≤ R) (henergy : midpointRadialEnergy R = 1) : ℝ × ℝ :=
  Classical.choose (exists_unique_midpointPiFiber_of_radial_root hR henergy)

theorem midpointRegularPreimageOfRadialRoot_spec
    (R : ℝ) (hR : 0 ≤ R) (henergy : midpointRadialEnergy R = 1) :
    midpointRegularPreimageOfRadialRoot R hR henergy ∈ midpointPiFiber ∧
      radiusSquared (midpointRegularPreimageOfRadialRoot R hR henergy) = R :=
  (Classical.choose_spec
    (exists_unique_midpointPiFiber_of_radial_root hR henergy)).1

def midpointRisingRegularPreimage (n : ℕ) : ℝ × ℝ :=
  midpointRegularPreimageOfRadialRoot (midpointRisingRadialRoot n)
    (by
      have h := (midpointRisingRadialRoot_spec n).1.1
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith)
    (midpointRisingRadialRoot_spec n).2

def midpointDescendingRegularPreimage (n : ℕ) : ℝ × ℝ :=
  midpointRegularPreimageOfRadialRoot (midpointDescendingRadialRoot n)
    (by
      have h := (midpointDescendingRadialRoot_spec n).1.1
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith)
    (midpointDescendingRadialRoot_spec n).2

theorem midpointRisingRegularPreimage_spec (n : ℕ) :
    midpointRisingRegularPreimage n ∈ midpointPiFiber ∧
      radiusSquared (midpointRisingRegularPreimage n) =
        midpointRisingRadialRoot n := by
  unfold midpointRisingRegularPreimage
  exact midpointRegularPreimageOfRadialRoot_spec _ _ _

theorem midpointDescendingRegularPreimage_spec (n : ℕ) :
    midpointDescendingRegularPreimage n ∈ midpointPiFiber ∧
      radiusSquared (midpointDescendingRegularPreimage n) =
        midpointDescendingRadialRoot n := by
  unfold midpointDescendingRegularPreimage
  exact midpointRegularPreimageOfRadialRoot_spec _ _ _

/-- Every radius strictly above four lies in one explicit length-two remote
period. -/
theorem exists_remote_full_period {R : ℝ} (hR : 4 < R) :
    ∃ n : ℕ, R ∈ Icc (4 + 2 * n : ℝ) (6 + 2 * n : ℝ) := by
  let q : ℝ := (R - 4) / 2
  have hq : 0 ≤ q := by dsimp [q]; linarith
  let n : ℕ := ⌊q⌋₊
  have hn_le : (n : ℝ) ≤ q := by
    exact Nat.floor_le hq
  have hq_lt : q < (n : ℝ) + 1 := by
    exact Nat.lt_floor_add_one q
  refine ⟨n, ?_⟩
  constructor <;> dsimp [q] at hn_le hq_lt <;> nlinarith

/-- The two canonical branch families exhaust the complete fiber above radius
four.  This is the explicit angular lift promised by the scalar
classification. -/
theorem remote_midpointPiFiber_complete_two_branch_classification
    {x : ℝ × ℝ} (hx : x ∈ midpointPiFiber) (hremote : 4 < radiusSquared x) :
    ∃ n : ℕ,
      x = midpointDescendingRegularPreimage n ∨
        x = midpointRisingRegularPreimage (n + 1) := by
  let R := radiusSquared x
  have henergy := midpointPiFiber_energy_eq_one hx
  rcases exists_remote_full_period hremote with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  rcases le_total R (5 + 2 * (n : ℝ)) with hdesc | hrise
  · left
    have hRdesc : R ∈ Icc (4 + 2 * n : ℝ) (5 + 2 * n : ℝ) :=
      ⟨hn.1, hdesc⟩
    have hroot_eq : R = midpointDescendingRadialRoot n :=
      midpointRadialEnergy_descending_root_unique n hRdesc
        (midpointDescendingRadialRoot_spec n).1 henergy
        (midpointDescendingRadialRoot_spec n).2
    exact midpointPiFiber_eq_of_radiusSquared_eq hx
      (midpointDescendingRegularPreimage_spec n).1
      (by rw [(midpointDescendingRegularPreimage_spec n).2, ← hroot_eq])
  · right
    have hRriseRaw : R ∈
        Icc (5 + 2 * (n : ℝ)) (6 + 2 * (n : ℝ)) := by
      constructor <;> nlinarith [hn.2]
    have hRrise : R ∈
        Icc (3 + 2 * ((n + 1 : ℕ) : ℝ))
          (4 + 2 * ((n + 1 : ℕ) : ℝ)) := by
      push_cast
      constructor <;> nlinarith [hRriseRaw.1, hRriseRaw.2]
    have hroot_eq : R = midpointRisingRadialRoot (n + 1) :=
      midpointRadialEnergy_rising_root_unique (n + 1) hRrise
        (midpointRisingRadialRoot_spec (n + 1)).1 henergy
        (midpointRisingRadialRoot_spec (n + 1)).2
    exact midpointPiFiber_eq_of_radiusSquared_eq hx
      (midpointRisingRegularPreimage_spec (n + 1)).1
      (by rw [(midpointRisingRegularPreimage_spec (n + 1)).2, ← hroot_eq])
theorem midpointPiFiber_det_ne_zero
    {x : ℝ × ℝ} (hx : x ∈ midpointPiFiber) :
    (straightInterpolationDerivative Real.pi (1 / 2 : ℝ) x).det ≠ 0 :=
  midpoint_pi_jacobian_det_ne_zero_of_energy_eq_one
    (by unfold radiusSquared; positivity)
    (midpointPiFiber_energy_eq_one hx) rfl

theorem isClosed_midpointPiFiber : IsClosed midpointPiFiber := by
  exact isClosed_eq
    (continuous_straightInterpolation Real.pi (1 / 2 : ℝ)) continuous_const

/-- The complete fixed-target fiber is discrete, not only its remote tail. -/
theorem isDiscrete_midpointPiFiber : IsDiscrete midpointPiFiber := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  let D : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    straightInterpolationDerivative Real.pi (1 / 2 : ℝ) x
  have hunit : IsUnit D.toLinearMap.det :=
    isUnit_iff_ne_zero.mpr (midpointPiFiber_det_ne_zero hx)
  let eLin : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    LinearMap.equivOfIsUnitDet hunit
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := eLin.toContinuousLinearEquiv
  have he : (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) = D := by
    apply ContinuousLinearMap.ext
    intro y
    exact LinearMap.equivOfIsUnitDet_apply hunit y
  have hstrict : HasStrictFDerivAt
      (straightInterpolation Real.pi (1 / 2 : ℝ))
      (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) x := by
    rw [he]
    exact hasStrictFDerivAt_straightInterpolation _ _ _
  let localInv : ℝ × ℝ → ℝ × ℝ :=
    hstrict.localInverse
      (straightInterpolation Real.pi (1 / 2 : ℝ)) e x
  have hleft : ∀ᶠ y in 𝓝 x,
      localInv (straightInterpolation Real.pi (1 / 2 : ℝ) y) = y := by
    simpa [localInv] using hstrict.eventually_left_inverse
  let s : Set (ℝ × ℝ) :=
    {y | localInv (straightInterpolation Real.pi (1 / 2 : ℝ) y) = y}
  have hs : s ∈ 𝓝 x := hleft
  rcases mem_nhds_iff.mp hs with ⟨u, hu_subset, hu_open, hxu⟩
  refine ⟨u, hu_open, ?_⟩
  ext y
  constructor
  · rintro ⟨hyu, hyfiber⟩
    have hyinv := hu_subset hyu
    have hxinv := hu_subset hxu
    have hyx : y = x := by
      calc
        y = localInv (straightInterpolation Real.pi (1 / 2 : ℝ) y) :=
          hyinv.symm
        _ = localInv (straightInterpolation Real.pi (1 / 2 : ℝ) x) := by
          rw [hyfiber, hx]
        _ = x := hxinv
    simp [hyx]
  · intro hy
    have hyx : y = x := by simpa using hy
    subst y
    exact ⟨hxu, hx⟩

/-- The complete actual fixed-target fiber is countable. -/
theorem countable_midpointPiFiber : midpointPiFiber.Countable :=
  IsLindelof.countable_of_isDiscrete
    (HereditarilyLindelofSpace.isLindelof midpointPiFiber)
    isDiscrete_midpointPiFiber

local instance countableSubtype_midpointPiFiber : Countable midpointPiFiber :=
  countable_midpointPiFiber.to_subtype

/-- A genuine complete countable enumeration of the full regular fiber.  The
index is the fiber subtype itself; later scalar branch coordinates may replace
it through an equivalence without weakening completeness. -/
def completeMidpointPiRegularEnumeration :
    CountableRegularPreimageEnumeration midpointPiFiber Real.pi
      (1 / 2 : ℝ) (1, 0) := by
  exact
    { point := Subtype.val
      hits := fun i => i.property
      complete := fun x hx => ⟨⟨x, hx⟩, rfl⟩
      injective := Subtype.val_injective
      noncritical := fun i => midpointPiFiber_det_ne_zero i.property }

/-- Every compact window meets the complete fiber in finitely many points. -/
theorem finite_midpointPiFiber_inter_compact
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    (midpointPiFiber ∩ K).Finite :=
  (hK.inter_left isClosed_midpointPiFiber).finite
    (isDiscrete_midpointPiFiber.mono inter_subset_left)

/-- The low-radius prefix is genuinely finite.  It is retained as a finite
correction term rather than silently discarded from the countable quotient. -/
theorem finite_lowMidpointPiFiber : lowMidpointPiFiber.Finite := by
  have hsubset : lowMidpointPiFiber ⊆
      midpointPiFiber ∩ Metric.closedBall ((0, 0) : ℝ × ℝ) 2 := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    rw [Metric.mem_closedBall]
    change dist x (0 : ℝ × ℝ) ≤ 2
    rw [dist_zero_right]
    have hnormSq :=
      VPSP.PlanarEnergyNormBridge.productNormSq_le_radiusSquared x
    have hnorm := norm_nonneg x
    nlinarith [hx.2]
  exact (finite_midpointPiFiber_inter_compact
    (ProperSpace.isCompact_closedBall ((0, 0) : ℝ × ℝ) 2)).subset hsubset

local instance finiteSubtype_lowMidpointPiFiber : Finite lowMidpointPiFiber :=
  finite_lowMidpointPiFiber.to_subtype

theorem remoteMidpointPiFiber_amplitude_eq_one
    {x : ℝ × ℝ} (hx : x ∈ remoteMidpointPiFiber) :
    midpointRadialAmplitudeSq (radiusSquared x) = 1 := by
  have hmidpoint : midpointInterpolation Real.pi x = (1, 0) := by
    rw [← straightInterpolation_half_eq_midpointInterpolation]
    exact hx.1
  have henergy : midpointRadialEnergy (radiusSquared x) = 1 := by
    have hradius := congrArg radiusSquared hmidpoint
    rw [radiusSquared_midpointInterpolation_pi] at hradius
    simpa [radiusSquared] using hradius
  exact midpointRadialAmplitudeSq_eq_one_of_energy_eq_one
    (le_trans (by norm_num) hx.2) henergy

theorem one_lt_abs_det_of_mem_remoteMidpointPiFiber
    {x : ℝ × ℝ} (hx : x ∈ remoteMidpointPiFiber) :
    1 < |(straightInterpolationDerivative Real.pi (1 / 2 : ℝ) x).det| :=
  one_lt_abs_midpoint_pi_jacobian_det_of_amplitude_eq_one
    hx.2 (remoteMidpointPiFiber_amplitude_eq_one hx) rfl

theorem isClosed_remoteMidpointPiFiber :
    IsClosed remoteMidpointPiFiber := by
  have hmap : Continuous
      (straightInterpolation Real.pi (1 / 2 : ℝ)) :=
    continuous_straightInterpolation _ _
  have hradius : Continuous radiusSquared := by
    unfold radiusSquared
    fun_prop
  change IsClosed
    ({x : ℝ × ℝ |
        straightInterpolation Real.pi (1 / 2 : ℝ) x = (1, 0)} ∩
      {x : ℝ × ℝ | 4 ≤ radiusSquared x})
  exact (isClosed_eq hmap continuous_const).inter
    (isClosed_le continuous_const hradius)

/-- Every remote fixed-target preimage has an inverse-function neighborhood
containing no other point of the fiber. -/
theorem isDiscrete_remoteMidpointPiFiber :
    IsDiscrete remoteMidpointPiFiber :=
  isDiscrete_midpointPiFiber.mono (by
    intro x hx
    exact hx.1)

/-- Local finiteness in its intrinsic compact-set form. -/
theorem finite_remoteMidpointPiFiber_inter_compact
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    (remoteMidpointPiFiber ∩ K).Finite :=
  (hK.inter_left isClosed_remoteMidpointPiFiber).finite
    (isDiscrete_remoteMidpointPiFiber.mono inter_subset_left)

/-- The remote actual vector fiber is countable. -/
theorem countable_remoteMidpointPiFiber :
    remoteMidpointPiFiber.Countable :=
  IsLindelof.countable_of_isDiscrete
    (HereditarilyLindelofSpace.isLindelof remoteMidpointPiFiber)
    isDiscrete_remoteMidpointPiFiber

/-! ## One canonical remote regular branch per oscillation band

This sequence is not advertised as a complete parameterization of the fiber:
there is also a rising-side root in each sufficiently remote period.  It is a
certified subseries used to test near-criticality and Gaussian summability
before the complete two-sided enumeration is formalized. -/

/-- A chosen level-one root in the descending half of band `n`. -/
def midpointSelectedRadialRoot (n : ℕ) : ℝ :=
  Classical.choose (exists_midpointRadialAmplitudeSq_eq_one_in_band n)

theorem midpointSelectedRadialRoot_mem_band (n : ℕ) :
    midpointSelectedRadialRoot n ∈
      Icc (4 + 2 * n : ℝ) (5 + 2 * n : ℝ) :=
  (Classical.choose_spec
    (exists_midpointRadialAmplitudeSq_eq_one_in_band n)).1

theorem midpointSelectedRadialRoot_amplitude (n : ℕ) :
    midpointRadialAmplitudeSq (midpointSelectedRadialRoot n) = 1 :=
  (Classical.choose_spec
    (exists_midpointRadialAmplitudeSq_eq_one_in_band n)).2

/-- Canonical-axis source for the selected radial root. -/
def midpointSelectedAxisSource (n : ℕ) : ℝ × ℝ :=
  (Real.sqrt (midpointSelectedRadialRoot n), 0)

theorem midpointSelectedRadialRoot_nonneg (n : ℕ) :
    0 ≤ midpointSelectedRadialRoot n := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hlower : (0 : ℝ) ≤ 4 + 2 * (n : ℝ) := by nlinarith
  exact hlower.trans (midpointSelectedRadialRoot_mem_band n).1

theorem midpointSelectedAxisSource_output_radius (n : ℕ) :
    radiusSquared
        (midpointInterpolation Real.pi (midpointSelectedAxisSource n)) =
      radiusSquared ((1, 0) : ℝ × ℝ) := by
  unfold midpointSelectedAxisSource
  rw [radiusSquared_midpointInterpolation_pi_axis _
    (midpointSelectedRadialRoot_nonneg n)]
  rw [midpointSelectedRadialRoot_amplitude]
  norm_num [radiusSquared]

/-- A compensating rotation sending the selected branch output to `(1,0)`. -/
def midpointSelectedPhase (n : ℕ) : ℝ :=
  Classical.choose (exists_rotate_eq_of_radiusSquared_eq
    (midpointSelectedAxisSource_output_radius n))

/-- The selected branch as an actual preimage of the fixed vector target. -/
def midpointSelectedRegularPreimage (n : ℕ) : ℝ × ℝ :=
  rotate (midpointSelectedPhase n) (midpointSelectedAxisSource n)

theorem midpointSelectedRegularPreimage_hits (n : ℕ) :
    straightInterpolation Real.pi (1 / 2 : ℝ)
      (midpointSelectedRegularPreimage n) = (1, 0) := by
  rw [straightInterpolation_half_eq_midpointInterpolation]
  unfold midpointSelectedRegularPreimage
  rw [midpointInterpolation_rotate]
  exact Classical.choose_spec (exists_rotate_eq_of_radiusSquared_eq
    (midpointSelectedAxisSource_output_radius n))

theorem radiusSquared_midpointSelectedRegularPreimage (n : ℕ) :
    radiusSquared (midpointSelectedRegularPreimage n) =
      midpointSelectedRadialRoot n := by
  unfold midpointSelectedRegularPreimage
  rw [radiusSquared_rotate]
  unfold midpointSelectedAxisSource radiusSquared
  dsimp
  rw [Real.sq_sqrt (midpointSelectedRadialRoot_nonneg n)]
  norm_num

theorem one_lt_abs_det_midpointSelectedRegularPreimage (n : ℕ) :
    1 < |(straightInterpolationDerivative Real.pi (1 / 2 : ℝ)
      (midpointSelectedRegularPreimage n)).det| := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hR : 4 ≤ midpointSelectedRadialRoot n :=
    (show (4 : ℝ) ≤ 4 + 2 * (n : ℝ) by nlinarith).trans
      (midpointSelectedRadialRoot_mem_band n).1
  exact one_lt_abs_midpoint_pi_jacobian_det_of_amplitude_eq_one
    hR (midpointSelectedRadialRoot_amplitude n)
    (radiusSquared_midpointSelectedRegularPreimage n)

/-- Actual Jacobian-weighted Gaussian mass of the selected fixed-target
branch. -/
def midpointSelectedRegularBranchWeight (n : ℕ) : ℝ :=
  (standardGaussianDensity (midpointSelectedRegularPreimage n)).toReal /
    |(straightInterpolationDerivative Real.pi (1 / 2 : ℝ)
      (midpointSelectedRegularPreimage n)).det|

/-- Explicit geometric majorant supplied by the Gaussian radial tail. -/
def midpointSelectedRegularBranchMajorant (n : ℕ) : ℝ :=
  Real.exp (-2) * Real.exp (-1) ^ n

theorem standardGaussianDensity_toReal_eq (x : ℝ × ℝ) :
    (standardGaussianDensity x).toReal =
      (2 * Real.pi)⁻¹ * Real.exp (-(radiusSquared x) / 2) := by
  unfold standardGaussianDensity
  rw [ENNReal.toReal_ofReal]
  positivity

/-! ## Complete remote two-branch majorants -/

def midpointPiFiberBranchWeight (x : ℝ × ℝ) : ℝ :=
  (standardGaussianDensity x).toReal /
    |(straightInterpolationDerivative Real.pi (1 / 2 : ℝ) x).det|

def midpointPiFiberBranchNumerator (x : ℝ × ℝ) : ℝ × ℝ :=
  midpointPiFiberBranchWeight x • (affineRadialTwist Real.pi x - x)

theorem midpointPiFiberBranchWeight_nonneg (x : ℝ × ℝ) :
    0 ≤ midpointPiFiberBranchWeight x := by
  unfold midpointPiFiberBranchWeight
  positivity

theorem midpointPiFiberBranchWeight_le_exp
    {x : ℝ × ℝ} (hx : x ∈ midpointPiFiber)
    (hremote : 4 ≤ radiusSquared x) :
    midpointPiFiberBranchWeight x ≤
      Real.exp (-(radiusSquared x) / 2) := by
  have henergy := midpointPiFiber_energy_eq_one hx
  have hamplitude := midpointRadialAmplitudeSq_eq_one_of_energy_eq_one
    (by unfold radiusSquared; positivity) henergy
  have hdet : 1 ≤
      |(straightInterpolationDerivative Real.pi (1 / 2 : ℝ) x).det| :=
    (one_lt_abs_midpoint_pi_jacobian_det_of_amplitude_eq_one
      hremote hamplitude rfl).le
  have hdensity_nonneg : 0 ≤ (standardGaussianDensity x).toReal :=
    ENNReal.toReal_nonneg
  have hnormalization : (2 * Real.pi)⁻¹ ≤ 1 := by
    rw [inv_le_one₀]
    · nlinarith [Real.pi_gt_three]
    · positivity
  calc
    midpointPiFiberBranchWeight x ≤ (standardGaussianDensity x).toReal := by
      exact div_le_self hdensity_nonneg hdet
    _ = (2 * Real.pi)⁻¹ * Real.exp (-(radiusSquared x) / 2) :=
      standardGaussianDensity_toReal_eq x
    _ ≤ Real.exp (-(radiusSquared x) / 2) :=
      mul_le_of_le_one_left (Real.exp_nonneg _) hnormalization

theorem norm_midpointPiFiberBranchNumerator_le
    {x : ℝ × ℝ} (hx : x ∈ midpointPiFiber)
    (hremote : 4 ≤ radiusSquared x) :
    ‖midpointPiFiberBranchNumerator x‖ ≤
      3 * radiusSquared x * Real.exp (-(radiusSquared x) / 2) := by
  have hweight := midpointPiFiberBranchWeight_le_exp hx hremote
  have hweight_nonneg := midpointPiFiberBranchWeight_nonneg x
  have hnormSq :=
    VPSP.PlanarEnergyNormBridge.productNormSq_le_radiusSquared x
  have hnorm : ‖x‖ ≤ radiusSquared x := by
    have hnorm0 := norm_nonneg x
    nlinarith [sq_nonneg (radiusSquared x - ‖x‖)]
  have hdrift : ‖affineRadialTwist Real.pi x - x‖ ≤
      3 * radiusSquared x := by
    calc
      ‖affineRadialTwist Real.pi x - x‖ ≤
          ‖affineRadialTwist Real.pi x‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ 2 * ‖x‖ + ‖x‖ := by
        gcongr
        exact VPSP.RadialTwistPositiveNoiseNumerator.norm_affineRadialTwist_le_two
          Real.pi x
      _ = 3 * ‖x‖ := by ring
      _ ≤ 3 * radiusSquared x := by gcongr
  unfold midpointPiFiberBranchNumerator
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hweight_nonneg]
  calc
    midpointPiFiberBranchWeight x * ‖affineRadialTwist Real.pi x - x‖ ≤
        Real.exp (-(radiusSquared x) / 2) * (3 * radiusSquared x) :=
      mul_le_mul hweight hdrift (norm_nonneg _) (Real.exp_nonneg _)
    _ = 3 * radiusSquared x * Real.exp (-(radiusSquared x) / 2) := by ring

/-- Complete remote branch index: `false` is descending period `n`, `true`
is the following rising half-period. -/
def midpointRemoteRegularPreimage (i : ℕ × Bool) : ℝ × ℝ :=
  if i.2 then midpointRisingRegularPreimage (i.1 + 1)
  else midpointDescendingRegularPreimage i.1

theorem midpointRemoteRegularPreimage_spec (i : ℕ × Bool) :
    midpointRemoteRegularPreimage i ∈ midpointPiFiber ∧
      4 ≤ radiusSquared (midpointRemoteRegularPreimage i) ∧
      radiusSquared (midpointRemoteRegularPreimage i) ≤ 6 + 2 * (i.1 : ℝ) := by
  rcases i with ⟨n, b⟩
  cases b <;> simp only [midpointRemoteRegularPreimage, Bool.false_eq_true,
    ↓reduceIte]
  · refine ⟨(midpointDescendingRegularPreimage_spec n).1, ?_, ?_⟩
    · rw [(midpointDescendingRegularPreimage_spec n).2]
      exact (show (4 : ℝ) ≤ 4 + 2 * (n : ℝ) by
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith).trans
        (midpointDescendingRadialRoot_spec n).1.1
    · rw [(midpointDescendingRegularPreimage_spec n).2]
      exact (midpointDescendingRadialRoot_spec n).1.2.trans (by norm_num)
  · refine ⟨(midpointRisingRegularPreimage_spec (n + 1)).1, ?_, ?_⟩
    · rw [(midpointRisingRegularPreimage_spec (n + 1)).2]
      have h := (midpointRisingRadialRoot_spec (n + 1)).1.1
      push_cast at h
      linarith
    · rw [(midpointRisingRegularPreimage_spec (n + 1)).2]
      have h := (midpointRisingRadialRoot_spec (n + 1)).1.2
      push_cast at h
      linarith

theorem midpointRemoteRegularPreimage_radius_lower (i : ℕ × Bool) :
    4 + 2 * (i.1 : ℝ) ≤ radiusSquared (midpointRemoteRegularPreimage i) := by
  rcases i with ⟨n, b⟩
  cases b <;> simp only [midpointRemoteRegularPreimage, Bool.false_eq_true,
    ↓reduceIte]
  · rw [(midpointDescendingRegularPreimage_spec n).2]
    exact (midpointDescendingRadialRoot_spec n).1.1
  · rw [(midpointRisingRegularPreimage_spec (n + 1)).2]
    have h := (midpointRisingRadialRoot_spec (n + 1)).1.1
    push_cast at h
    linarith

def midpointRemoteBranchWeight (i : ℕ × Bool) : ℝ :=
  midpointPiFiberBranchWeight (midpointRemoteRegularPreimage i)

def midpointRemoteBranchNumerator (i : ℕ × Bool) : ℝ × ℝ :=
  midpointPiFiberBranchNumerator (midpointRemoteRegularPreimage i)

def midpointRemoteBranchWeightMajorant (i : ℕ × Bool) : ℝ :=
  Real.exp (-2) * Real.exp (-1) ^ i.1

def midpointRemoteBranchNumeratorMajorant (i : ℕ × Bool) : ℝ :=
  (18 + 6 * i.1) * Real.exp (-2) * Real.exp (-1) ^ i.1

theorem midpointRemoteBranchWeight_le_majorant (i : ℕ × Bool) :
    midpointRemoteBranchWeight i ≤ midpointRemoteBranchWeightMajorant i := by
  have hspec := midpointRemoteRegularPreimage_spec i
  have hbound := midpointPiFiberBranchWeight_le_exp hspec.1 hspec.2.1
  have hlower := midpointRemoteRegularPreimage_radius_lower i
  calc
    midpointRemoteBranchWeight i ≤
        Real.exp (-(radiusSquared (midpointRemoteRegularPreimage i)) / 2) := hbound
    _ ≤ Real.exp (-(4 + 2 * (i.1 : ℝ)) / 2) := by
      rw [Real.exp_le_exp]
      linarith
    _ = midpointRemoteBranchWeightMajorant i := by
      unfold midpointRemoteBranchWeightMajorant
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

theorem norm_midpointRemoteBranchNumerator_le_majorant (i : ℕ × Bool) :
    ‖midpointRemoteBranchNumerator i‖ ≤
      midpointRemoteBranchNumeratorMajorant i := by
  have hspec := midpointRemoteRegularPreimage_spec i
  have hnum := norm_midpointPiFiberBranchNumerator_le hspec.1 hspec.2.1
  have hweightExp :
      Real.exp (-(radiusSquared (midpointRemoteRegularPreimage i)) / 2) ≤
        Real.exp (-2) * Real.exp (-1) ^ i.1 := by
    have hlower := midpointRemoteRegularPreimage_radius_lower i
    calc
      Real.exp (-(radiusSquared (midpointRemoteRegularPreimage i)) / 2) ≤
          Real.exp (-(4 + 2 * (i.1 : ℝ)) / 2) := by
        rw [Real.exp_le_exp]
        linarith
      _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
  calc
    ‖midpointRemoteBranchNumerator i‖ ≤
        3 * radiusSquared (midpointRemoteRegularPreimage i) *
          Real.exp (-(radiusSquared (midpointRemoteRegularPreimage i)) / 2) := hnum
    _ ≤ (18 + 6 * (i.1 : ℝ)) *
          (Real.exp (-2) * Real.exp (-1) ^ i.1) := by
      have hfactor :
          3 * radiusSquared (midpointRemoteRegularPreimage i) ≤
            18 + 6 * (i.1 : ℝ) := by
        nlinarith [hspec.2.2]
      have hupper_nonneg : 0 ≤ 18 + 6 * (i.1 : ℝ) := by
        have hn : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
        nlinarith
      exact mul_le_mul hfactor hweightExp (Real.exp_nonneg _) hupper_nonneg
    _ = midpointRemoteBranchNumeratorMajorant i := by
      unfold midpointRemoteBranchNumeratorMajorant
      ring

theorem summable_midpointRemoteBranchWeightMajorant :
    Summable midpointRemoteBranchWeightMajorant := by
  have hg : Summable (fun n : ℕ =>
      Real.exp (-2) * Real.exp (-1) ^ n) :=
    (summable_geometric_of_lt_one (by positivity)
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _
  refine (summable_prod_of_nonneg
    (f := midpointRemoteBranchWeightMajorant) (by
      intro i
      unfold midpointRemoteBranchWeightMajorant
      positivity)).2 ⟨?_, ?_⟩
  · intro n
    exact summable_of_hasFiniteSupport (Set.toFinite _)
  · simpa [midpointRemoteBranchWeightMajorant] using hg.mul_left 2

theorem summable_midpointRemoteBranchNumeratorMajorant :
    Summable midpointRemoteBranchNumeratorMajorant := by
  have hq : ‖Real.exp (-1)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    norm_num
  have hlinear :=
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hq).mul_left
      (6 * Real.exp (-2))
  have hconstant :=
    (summable_geometric_of_norm_lt_one hq).mul_left
      (18 * Real.exp (-2))
  have hg : Summable (fun n : ℕ =>
      (18 + 6 * (n : ℝ)) * Real.exp (-2) * Real.exp (-1) ^ n) := by
    refine (hconstant.add hlinear).congr ?_
    intro n
    simp only [pow_one]
    ring
  refine (summable_prod_of_nonneg
    (f := midpointRemoteBranchNumeratorMajorant) (by
      intro i
      unfold midpointRemoteBranchNumeratorMajorant
      positivity)).2 ⟨?_, ?_⟩
  · intro n
    exact summable_of_hasFiniteSupport (Set.toFinite _)
  · simpa [midpointRemoteBranchNumeratorMajorant] using hg.mul_left 2

theorem summable_midpointRemoteBranchWeight :
    Summable midpointRemoteBranchWeight :=
  Summable.of_nonneg_of_le
    (fun _ => midpointPiFiberBranchWeight_nonneg _)
    midpointRemoteBranchWeight_le_majorant
    summable_midpointRemoteBranchWeightMajorant

theorem summable_midpointRemoteBranchNumerator :
    Summable midpointRemoteBranchNumerator :=
  summable_midpointRemoteBranchNumeratorMajorant.of_norm_bounded
    norm_midpointRemoteBranchNumerator_le_majorant

/-! ## Complete countable-fiber summability

The remote two-branch parameterization is exhaustive only above squared
radius four.  We now adjoin the finite low-radius prefix and transfer the
remote majorants to the complete fiber subtype.  The resulting summability
statements concern the actual full fixed-target fiber, not a chosen
subseries. -/

/-- A concrete cover of the complete fiber by its finite low-radius prefix
and the exhaustive remote two-branch family.  It need not be injective at the
cutoff; surjectivity is enough to transfer absolute summability to the fiber. -/
def midpointPiExplicitBranchIndex := lowMidpointPiFiber ⊕ (ℕ × Bool)

def midpointPiExplicitBranchPoint :
    midpointPiExplicitBranchIndex → midpointPiFiber
  | Sum.inl x => ⟨x.1, x.2.1⟩
  | Sum.inr i =>
      ⟨midpointRemoteRegularPreimage i,
        (midpointRemoteRegularPreimage_spec i).1⟩

theorem midpointPiExplicitBranchPoint_surjective :
    Function.Surjective midpointPiExplicitBranchPoint := by
  intro x
  by_cases hlow : radiusSquared x.1 ≤ 4
  · refine ⟨Sum.inl ⟨x.1, x.2, hlow⟩, ?_⟩
    apply Subtype.ext
    rfl
  · have hremote : 4 < radiusSquared x.1 := lt_of_not_ge hlow
    rcases remote_midpointPiFiber_complete_two_branch_classification
      x.2 hremote with ⟨n, hdesc | hrise⟩
    · refine ⟨Sum.inr (n, false), ?_⟩
      apply Subtype.ext
      simpa [midpointPiExplicitBranchPoint, midpointRemoteRegularPreimage]
        using hdesc.symm
    · refine ⟨Sum.inr (n, true), ?_⟩
      apply Subtype.ext
      simpa [midpointPiExplicitBranchPoint, midpointRemoteRegularPreimage]
        using hrise.symm

theorem summable_completeMidpointPiFiberBranchWeight :
    Summable (fun x : midpointPiFiber => midpointPiFiberBranchWeight x.1) := by
  let f : midpointPiFiber → ℝ :=
    fun x => midpointPiFiberBranchWeight x.1
  have hlow : Summable (fun x : lowMidpointPiFiber =>
      f (midpointPiExplicitBranchPoint (Sum.inl x))) :=
    summable_of_hasFiniteSupport (Set.toFinite _)
  have hremote : Summable (fun i : ℕ × Bool =>
      f (midpointPiExplicitBranchPoint (Sum.inr i))) := by
    change Summable midpointRemoteBranchWeight
    exact summable_midpointRemoteBranchWeight
  have hcover : Summable (fun i : midpointPiExplicitBranchIndex =>
      f (midpointPiExplicitBranchPoint i)) :=
    Summable.sum _ hlow hremote
  rcases midpointPiExplicitBranchPoint_surjective.hasRightInverse with
    ⟨branchSection, hsection⟩
  have hselected := hcover.comp_injective hsection.injective
  refine hselected.congr ?_
  intro x
  dsimp only [Function.comp_apply, f]
  rw [hsection x]

theorem summable_completeMidpointPiFiberBranchNumerator :
    Summable (fun x : midpointPiFiber => midpointPiFiberBranchNumerator x.1) := by
  let f : midpointPiFiber → ℝ × ℝ :=
    fun x => midpointPiFiberBranchNumerator x.1
  have hlow : Summable (fun x : lowMidpointPiFiber =>
      f (midpointPiExplicitBranchPoint (Sum.inl x))) :=
    summable_of_hasFiniteSupport (Set.toFinite _)
  have hremote : Summable (fun i : ℕ × Bool =>
      f (midpointPiExplicitBranchPoint (Sum.inr i))) := by
    change Summable midpointRemoteBranchNumerator
    exact summable_midpointRemoteBranchNumerator
  have hcover : Summable (fun i : midpointPiExplicitBranchIndex =>
      f (midpointPiExplicitBranchPoint i)) :=
    Summable.sum _ hlow hremote
  rcases midpointPiExplicitBranchPoint_surjective.hasRightInverse with
    ⟨branchSection, hsection⟩
  have hselected := hcover.comp_injective hsection.injective
  refine hselected.congr ?_
  intro x
  dsimp only [Function.comp_apply, f]
  rw [hsection x]

theorem summable_completeMidpointPiRegularBranchWeight :
    Summable (countableRegularBranchWeight
      completeMidpointPiRegularEnumeration) := by
  change Summable (fun x : midpointPiFiber =>
    midpointPiFiberBranchWeight x.1)
  exact summable_completeMidpointPiFiberBranchWeight

theorem summable_completeMidpointPiRegularBranchNumerator :
    Summable (fun i =>
      countableRegularBranchWeight completeMidpointPiRegularEnumeration i •
        countableRegularBranchDrift completeMidpointPiRegularEnumeration i) := by
  change Summable (fun x : midpointPiFiber =>
    midpointPiFiberBranchNumerator x.1)
  exact summable_completeMidpointPiFiberBranchNumerator

local instance nonemptySubtype_midpointPiFiber : Nonempty midpointPiFiber :=
  ⟨⟨midpointDescendingRegularPreimage 0,
    (midpointDescendingRegularPreimage_spec 0).1⟩⟩

/-- The complete actual `(1,0)` midpoint fiber instantiates the countable
Tannery quotient.  Only the positive-noise, eventually uniform domination
hypotheses remain external; zero-noise enumeration and summability are fully
discharged here. -/
theorem completeMidpointPiRegularVelocity_tendsto
    {A : Type*} {l : Filter A}
    (branchDenominator : A → midpointPiFiber → ℝ)
    (denominatorBound : midpointPiFiber → ℝ)
    (branchNumerator : A → midpointPiFiber → ℝ × ℝ)
    (numeratorBound : midpointPiFiber → ℝ)
    (hdenBound : Summable denominatorBound)
    (hnumBound : Summable numeratorBound)
    (hdenBranch : ∀ i, Tendsto (fun a => branchDenominator a i) l
      (𝓝 (countableRegularBranchWeight
        completeMidpointPiRegularEnumeration i)))
    (hnumBranch : ∀ i, Tendsto (fun a => branchNumerator a i) l
      (𝓝 (countableRegularBranchWeight
        completeMidpointPiRegularEnumeration i •
        countableRegularBranchDrift completeMidpointPiRegularEnumeration i)))
    (hdenDom : ∀ᶠ a in l, ∀ i,
      ‖branchDenominator a i‖ ≤ denominatorBound i)
    (hnumDom : ∀ᶠ a in l, ∀ i,
      ‖branchNumerator a i‖ ≤ numeratorBound i) :
    Tendsto
      (fun a => branchVelocity (∑' i, branchNumerator a i)
        (∑' i, branchDenominator a i)) l
      (𝓝 (branchVelocity
        (totalCountableRegularBranchNumerator
          completeMidpointPiRegularEnumeration)
        (totalCountableRegularBranchWeight
          completeMidpointPiRegularEnumeration))) := by
  exact countableRegularBranchVelocity_tendsto
    completeMidpointPiRegularEnumeration branchDenominator denominatorBound
    branchNumerator numeratorBound
    summable_completeMidpointPiRegularBranchWeight hdenBound hnumBound
    hdenBranch hnumBranch hdenDom hnumDom

theorem midpointSelectedRegularBranchMajorant_summable :
    Summable midpointSelectedRegularBranchMajorant := by
  unfold midpointSelectedRegularBranchMajorant
  exact (summable_geometric_of_lt_one (by positivity)
    (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _

/-- The selected genuine branch mass is dominated by an explicit geometric
Gaussian sequence.  The determinant contributes no blow-up because it is
uniformly larger than one in absolute value. -/
theorem midpointSelectedRegularBranchWeight_le_majorant (n : ℕ) :
    midpointSelectedRegularBranchWeight n ≤
      midpointSelectedRegularBranchMajorant n := by
  have hdensity_nonneg :
      0 ≤ (standardGaussianDensity
        (midpointSelectedRegularPreimage n)).toReal := ENNReal.toReal_nonneg
  have hdet_one :
      1 ≤ |(straightInterpolationDerivative Real.pi (1 / 2 : ℝ)
        (midpointSelectedRegularPreimage n)).det| :=
    (one_lt_abs_det_midpointSelectedRegularPreimage n).le
  have hquotient : midpointSelectedRegularBranchWeight n ≤
      (standardGaussianDensity
        (midpointSelectedRegularPreimage n)).toReal := by
    unfold midpointSelectedRegularBranchWeight
    exact div_le_self hdensity_nonneg hdet_one
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hnormalization : (2 * Real.pi)⁻¹ ≤ 1 := by
    rw [inv_le_one₀]
    · nlinarith
    · positivity
  have hroot_lower := (midpointSelectedRadialRoot_mem_band n).1
  calc
    midpointSelectedRegularBranchWeight n ≤
        (standardGaussianDensity
          (midpointSelectedRegularPreimage n)).toReal := hquotient
    _ = (2 * Real.pi)⁻¹ *
        Real.exp (-(midpointSelectedRadialRoot n) / 2) := by
      rw [standardGaussianDensity_toReal_eq,
        radiusSquared_midpointSelectedRegularPreimage]
    _ ≤ Real.exp (-(midpointSelectedRadialRoot n) / 2) := by
      exact mul_le_of_le_one_left (Real.exp_nonneg _) hnormalization
    _ ≤ Real.exp (-(4 + 2 * (n : ℝ)) / 2) := by
      rw [Real.exp_le_exp]
      linarith
    _ = midpointSelectedRegularBranchMajorant n := by
      unfold midpointSelectedRegularBranchMajorant
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

theorem midpointSelectedRegularBranchWeight_nonneg (n : ℕ) :
    0 ≤ midpointSelectedRegularBranchWeight n := by
  unfold midpointSelectedRegularBranchWeight
  positivity

/-- Absolute summability of the original selected descending subfamily.  The
complete two-family theorem above supersedes this as the global result; this
lemma is retained as a useful one-sided corollary. -/
theorem summable_midpointSelectedRegularBranchWeight :
    Summable midpointSelectedRegularBranchWeight :=
  Summable.of_nonneg_of_le midpointSelectedRegularBranchWeight_nonneg
    midpointSelectedRegularBranchWeight_le_majorant
    midpointSelectedRegularBranchMajorant_summable

/-! ## Selected-branch vector numerator

The scalar tail alone is insufficient for the posterior velocity.  The drift
has only linear radial growth, so the same Gaussian tail also dominates the
actual vector numerator by a degree-one polynomial times a geometric series.
This legacy selected-subfamily estimate is retained independently of the
complete remote numerator theorem above.
-/

def midpointSelectedRegularBranchNumerator (n : ℕ) : ℝ × ℝ :=
  midpointSelectedRegularBranchWeight n •
    (affineRadialTwist Real.pi (midpointSelectedRegularPreimage n) -
      midpointSelectedRegularPreimage n)

def midpointSelectedRegularBranchNumeratorMajorant (n : ℕ) : ℝ :=
  (15 + 6 * n) * Real.exp (-2) * Real.exp (-1) ^ n

theorem norm_midpointSelectedRegularPreimage_le_radiusSq (n : ℕ) :
    ‖midpointSelectedRegularPreimage n‖ ≤
      midpointSelectedRadialRoot n := by
  have hsq :=
    VPSP.PlanarEnergyNormBridge.productNormSq_le_radiusSquared
      (midpointSelectedRegularPreimage n)
  rw [radiusSquared_midpointSelectedRegularPreimage] at hsq
  have hR := (midpointSelectedRadialRoot_mem_band n).1
  have hnorm := norm_nonneg (midpointSelectedRegularPreimage n)
  nlinarith [sq_nonneg
    (midpointSelectedRadialRoot n -
      ‖midpointSelectedRegularPreimage n‖)]

theorem norm_midpointSelectedRegularBranchDrift_le (n : ℕ) :
    ‖affineRadialTwist Real.pi (midpointSelectedRegularPreimage n) -
        midpointSelectedRegularPreimage n‖ ≤
      3 * midpointSelectedRadialRoot n := by
  calc
    ‖affineRadialTwist Real.pi (midpointSelectedRegularPreimage n) -
        midpointSelectedRegularPreimage n‖ ≤
        ‖affineRadialTwist Real.pi (midpointSelectedRegularPreimage n)‖ +
          ‖midpointSelectedRegularPreimage n‖ := norm_sub_le _ _
    _ ≤ 2 * ‖midpointSelectedRegularPreimage n‖ +
          ‖midpointSelectedRegularPreimage n‖ := by
      gcongr
      exact VPSP.RadialTwistPositiveNoiseNumerator.norm_affineRadialTwist_le_two
        Real.pi (midpointSelectedRegularPreimage n)
    _ = 3 * ‖midpointSelectedRegularPreimage n‖ := by ring
    _ ≤ 3 * midpointSelectedRadialRoot n := by
      gcongr
      exact norm_midpointSelectedRegularPreimage_le_radiusSq n

theorem midpointSelectedRegularBranchNumeratorMajorant_summable :
    Summable midpointSelectedRegularBranchNumeratorMajorant := by
  have hq : ‖Real.exp (-1)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    norm_num
  have hlinear :=
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hq).mul_left
      (6 * Real.exp (-2))
  have hconstant :=
    (summable_geometric_of_norm_lt_one hq).mul_left
      (15 * Real.exp (-2))
  refine (hconstant.add hlinear).congr ?_
  intro n
  simp only [midpointSelectedRegularBranchNumeratorMajorant, pow_one]
  ring

theorem norm_midpointSelectedRegularBranchNumerator_le_majorant (n : ℕ) :
    ‖midpointSelectedRegularBranchNumerator n‖ ≤
      midpointSelectedRegularBranchNumeratorMajorant n := by
  have hweight := midpointSelectedRegularBranchWeight_le_majorant n
  have hweight_nonneg := midpointSelectedRegularBranchWeight_nonneg n
  have hdrift := norm_midpointSelectedRegularBranchDrift_le n
  have hRupper := (midpointSelectedRadialRoot_mem_band n).2
  unfold midpointSelectedRegularBranchNumerator
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hweight_nonneg]
  calc
    midpointSelectedRegularBranchWeight n *
        ‖affineRadialTwist Real.pi (midpointSelectedRegularPreimage n) -
          midpointSelectedRegularPreimage n‖ ≤
        midpointSelectedRegularBranchMajorant n *
          (3 * midpointSelectedRadialRoot n) := by
      exact mul_le_mul hweight hdrift (norm_nonneg _)
        (by unfold midpointSelectedRegularBranchMajorant; positivity)
    _ ≤ midpointSelectedRegularBranchMajorant n *
          (15 + 6 * (n : ℝ)) := by
      have hfactor : 3 * midpointSelectedRadialRoot n ≤
          15 + 6 * (n : ℝ) := by
        calc
          3 * midpointSelectedRadialRoot n ≤ 3 * (5 + 2 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hRupper (by norm_num)
          _ = 15 + 6 * (n : ℝ) := by ring
      exact mul_le_mul_of_nonneg_left hfactor
        (by unfold midpointSelectedRegularBranchMajorant; positivity)
    _ = midpointSelectedRegularBranchNumeratorMajorant n := by
      unfold midpointSelectedRegularBranchMajorant
        midpointSelectedRegularBranchNumeratorMajorant
      ring

theorem summable_midpointSelectedRegularBranchNumerator :
    Summable midpointSelectedRegularBranchNumerator :=
  midpointSelectedRegularBranchNumeratorMajorant_summable.of_norm_bounded
    norm_midpointSelectedRegularBranchNumerator_le_majorant

/-- Every finite cardinal embeds into the actual full vector fiber over
`(1, 0)`.  The angular lift is obtained by rotating each canonical-axis
output onto the fixed target and then using midpoint rotation equivariance.
Distinct squared source radii make the lifted source points distinct. -/
theorem exists_injective_regular_midpoint_pi_preimages (N : ℕ) :
    ∃ points : Fin N → ℝ × ℝ,
      Function.Injective points ∧
      (∀ i,
        straightInterpolation Real.pi (1 / 2 : ℝ) (points i) = (1, 0)) ∧
      ∀ i,
        (straightInterpolationDerivative Real.pi (1 / 2 : ℝ)
          (points i)).det ≠ 0 := by
  classical
  rcases exists_injective_midpointRadialAmplitudeSq_roots N with
    ⟨roots, hroots_injective, hroots⟩
  let axisSource : Fin N → ℝ × ℝ := fun i => (Real.sqrt (roots i), 0)
  have hroot_nonneg (i : Fin N) : 0 ≤ roots i := by
    have hi_nonneg : (0 : ℝ) ≤ 4 + 2 * ((i : ℕ) : ℝ) := by
      have hi : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact hi_nonneg.trans (hroots i).1.1
  have houtput_radius (i : Fin N) :
      radiusSquared (midpointInterpolation Real.pi (axisSource i)) =
        radiusSquared ((1, 0) : ℝ × ℝ) := by
    change radiusSquared
        (midpointInterpolation Real.pi (Real.sqrt (roots i), 0)) = _
    rw [radiusSquared_midpointInterpolation_pi_axis _ (hroot_nonneg i)]
    rw [(hroots i).2]
    norm_num [radiusSquared]
  choose φ hφ using fun i : Fin N =>
    exists_rotate_eq_of_radiusSquared_eq (houtput_radius i)
  let points : Fin N → ℝ × ℝ := fun i => rotate (φ i) (axisSource i)
  have hpoint_radius (i : Fin N) : radiusSquared (points i) = roots i := by
    dsimp [points]
    rw [radiusSquared_rotate]
    dsimp [axisSource, radiusSquared]
    rw [Real.sq_sqrt (hroot_nonneg i)]
    norm_num
  refine ⟨points, ?_, ?_, ?_⟩
  · intro i j hij
    apply hroots_injective
    calc
      roots i = radiusSquared (points i) := (hpoint_radius i).symm
      _ = radiusSquared (points j) := congrArg radiusSquared hij
      _ = roots j := hpoint_radius j
  · intro i
    dsimp [points]
    rw [straightInterpolation_half_eq_midpointInterpolation]
    rw [midpointInterpolation_rotate]
    exact hφ i
  · intro i
    have hroot_ge_four : 4 ≤ roots i := by
      have hi : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      exact (show (4 : ℝ) ≤ 4 + 2 * ((i : ℕ) : ℝ) by nlinarith).trans
        (hroots i).1.1
    exact midpoint_pi_jacobian_det_ne_zero_of_amplitude_eq_one
      hroot_ge_four (hroots i).2 (hpoint_radius i)

/-- Forgetting transversality recovers the finite-cardinal embedding into the
full vector fiber. -/
theorem exists_injective_midpoint_pi_preimages (N : ℕ) :
    ∃ points : Fin N → ℝ × ℝ,
      Function.Injective points ∧
      ∀ i, midpointInterpolation Real.pi (points i) = (1, 0) := by
  rcases exists_injective_regular_midpoint_pi_preimages N with
    ⟨points, hpoints, hhits, _⟩
  refine ⟨points, hpoints, ?_⟩
  intro i
  rw [← straightInterpolation_half_eq_midpointInterpolation]
  exact hhits i

/-- The actual full midpoint fiber over `(1, 0)` is infinite.  This rules out
an exhaustive `Fintype` branch enumeration for the intended object, rather
than merely showing that one particular enumeration was incomplete. -/
theorem midpoint_pi_fiber_infinite :
    ({x : ℝ × ℝ | midpointInterpolation Real.pi x = (1, 0)} :
      Set (ℝ × ℝ)).Infinite := by
  intro hfinite
  let fiber : Set (ℝ × ℝ) :=
    {x | midpointInterpolation Real.pi x = (1, 0)}
  have hfiber_finite : fiber.Finite := by
    simpa [fiber] using hfinite
  letI : Finite fiber := hfiber_finite.to_subtype
  letI : Fintype fiber := Fintype.ofFinite fiber
  let N := Fintype.card fiber + 1
  rcases exists_injective_midpoint_pi_preimages N with
    ⟨points, hpoints_injective, hpoints_hit⟩
  let lifted : Fin N → fiber := fun i =>
    ⟨points i, by simpa [fiber] using hpoints_hit i⟩
  have hlifted_injective : Function.Injective lifted := by
    intro i j hij
    apply hpoints_injective
    exact congrArg Subtype.val hij
  have hcard := Fintype.card_le_of_injective lifted hlifted_injective
  simp [N] at hcard

/-- Even after removing every critical source point, the fixed vector fiber
over `(1, 0)` remains infinite. -/
theorem midpoint_pi_regular_fiber_infinite :
    ({x : ℝ × ℝ |
        straightInterpolation Real.pi (1 / 2 : ℝ) x = (1, 0) ∧
        (straightInterpolationDerivative Real.pi (1 / 2 : ℝ) x).det ≠ 0} :
      Set (ℝ × ℝ)).Infinite := by
  intro hfinite
  let regularFiber : Set (ℝ × ℝ) :=
    {x |
      straightInterpolation Real.pi (1 / 2 : ℝ) x = (1, 0) ∧
      (straightInterpolationDerivative Real.pi (1 / 2 : ℝ) x).det ≠ 0}
  have hregular_finite : regularFiber.Finite := by
    simpa [regularFiber] using hfinite
  letI : Finite regularFiber := hregular_finite.to_subtype
  letI : Fintype regularFiber := Fintype.ofFinite regularFiber
  let N := Fintype.card regularFiber + 1
  rcases exists_injective_regular_midpoint_pi_preimages N with
    ⟨points, hpoints_injective, hpoints_hit, hpoints_regular⟩
  let lifted : Fin N → regularFiber := fun i =>
    ⟨points i, by
      simpa [regularFiber] using And.intro (hpoints_hit i) (hpoints_regular i)⟩
  have hlifted_injective : Function.Injective lifted := by
    intro i j hij
    apply hpoints_injective
    exact congrArg Subtype.val hij
  have hcard := Fintype.card_le_of_injective lifted hlifted_injective
  simp [N] at hcard

end

end VPSP.RadialTwistMidpointInfiniteRadialFibers

#print axioms VPSP.RadialTwistMidpointInfiniteRadialFibers.continuous_midpointRadialAmplitudeSq
#print axioms VPSP.RadialTwistMidpointInfiniteRadialFibers.radiusSquared_midpointInterpolation_pi_axis
#print axioms VPSP.RadialTwistMidpointInfiniteRadialFibers.exists_unique_midpointRadialEnergy_eq_one_in_rising_band
#print axioms VPSP.RadialTwistMidpointInfiniteRadialFibers.exists_unique_midpointRadialEnergy_eq_one_in_descending_band
#print axioms VPSP.RadialTwistMidpointInfiniteRadialFibers.midpointRadialEnergy_full_period_ncard_le_two
#print axioms VPSP.RadialTwistMidpointInfiniteRadialFibers.exists_midpointRadialAmplitudeSq_eq_one_in_band
#print axioms VPSP.RadialTwistMidpointInfiniteRadialFibers.exists_injective_midpointRadialAmplitudeSq_roots
#print axioms VPSP.RadialTwistMidpointInfiniteRadialFibers.one_lt_abs_midpoint_pi_jacobian_det_of_amplitude_eq_one
#print axioms VPSP.RadialTwistMidpointInfiniteRadialFibers.midpoint_pi_jacobian_det_ne_zero_of_amplitude_eq_one
#print axioms VPSP.RadialTwistMidpointInfiniteRadialFibers.isDiscrete_remoteMidpointPiFiber
#print axioms VPSP.RadialTwistMidpointInfiniteRadialFibers.finite_remoteMidpointPiFiber_inter_compact
#print axioms VPSP.RadialTwistMidpointInfiniteRadialFibers.countable_remoteMidpointPiFiber
#print axioms VPSP.RadialTwistMidpointInfiniteRadialFibers.midpoint_pi_jacobian_det_ne_zero_of_energy_eq_one
#print axioms VPSP.RadialTwistMidpointInfiniteRadialFibers.midpointPiFiber_eq_of_radiusSquared_eq
#print axioms VPSP.RadialTwistMidpointInfiniteRadialFibers.finite_lowMidpointPiFiber
#print axioms VPSP.RadialTwistMidpointInfiniteRadialFibers.remote_midpointPiFiber_complete_two_branch_classification
#print axioms VPSP.RadialTwistMidpointInfiniteRadialFibers.summable_midpointRemoteBranchWeight
#print axioms VPSP.RadialTwistMidpointInfiniteRadialFibers.summable_midpointRemoteBranchNumerator
#print axioms VPSP.RadialTwistMidpointInfiniteRadialFibers.summable_completeMidpointPiRegularBranchWeight
#print axioms VPSP.RadialTwistMidpointInfiniteRadialFibers.summable_completeMidpointPiRegularBranchNumerator
#print axioms VPSP.RadialTwistMidpointInfiniteRadialFibers.completeMidpointPiRegularVelocity_tendsto
#print axioms VPSP.RadialTwistMidpointInfiniteRadialFibers.summable_midpointSelectedRegularBranchWeight
#print axioms VPSP.RadialTwistMidpointInfiniteRadialFibers.summable_midpointSelectedRegularBranchNumerator
#print axioms VPSP.RadialTwistMidpointInfiniteRadialFibers.exists_injective_regular_midpoint_pi_preimages
#print axioms VPSP.RadialTwistMidpointInfiniteRadialFibers.exists_injective_midpoint_pi_preimages
#print axioms VPSP.RadialTwistMidpointInfiniteRadialFibers.midpoint_pi_fiber_infinite
#print axioms VPSP.RadialTwistMidpointInfiniteRadialFibers.midpoint_pi_regular_fiber_infinite
