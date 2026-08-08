import Research.NoiseSelectedRectification.RadialTwistPosteriorMaximalContinuation

/-!
# A compatible posterior characteristic on the whole preterminal domain

CM5 constructs an actual segment on every compact interval `[0,T]`, `T < 1`.
This file packages those segments into one compatible projective family.  It
does not assert a value at `t = 1`, terminal integrability, or a refresh-uniform
limit.
-/

namespace VPSP.RadialTwistPosteriorPreterminalCharacteristic

open Set
open VPSP.RadialTwistPosteriorMaximalContinuation

noncomputable section

/-- One actual posterior characteristic on `[0,1)` represented by compatible
compact-preterminal segments.  The compatibility field prevents independent
choice of unrelated solutions at different terminal times. -/
structure PreterminalPosteriorCharacteristic
    (kappa c : ℝ) (z0 : ℝ × ℝ) where
  segment : ∀ T : ℝ, 0 ≤ T → T < 1 → ForwardPosteriorSegment kappa c z0 T
  compatible : ∀ {S T : ℝ}
      (hS0 : 0 ≤ S) (hS1 : S < 1) (hT0 : 0 ≤ T) (hT1 : T < 1),
    EqOn (segment S hS0 hS1).curve (segment T hT0 hT1).curve
      (Icc (0 : ℝ) (min S T))

/-- CM5 produces a coherent preterminal characteristic, not merely an
unrelated existential solution for each compact interval. -/
theorem exists_preterminalPosteriorCharacteristic
    {kappa c : ℝ} {z0 : ℝ × ℝ}
    (hkappa : 0 < kappa) (hc : 0 < c) (hc1 : c < 1) :
    Nonempty (PreterminalPosteriorCharacteristic kappa c z0) := by
  let seg : ∀ T : ℝ, 0 ≤ T → T < 1 → ForwardPosteriorSegment kappa c z0 T :=
    fun T hT0 hT1 => Classical.choice
      (exists_actual_posterior_characteristic_on_compact_preterminal
        hkappa hc hc1 hT0 hT1)
  refine ⟨{
    segment := seg
    compatible := ?_ }⟩
  intro S T hS0 hS1 hT0 hT1
  let U : ℝ := max S T
  have hU0 : 0 ≤ U := hS0.trans (le_max_left S T)
  have hU1 : U < 1 := max_lt hS1 hT1
  exact ForwardPosteriorSegment.eqOn_common_interval
    hkappa hc hc1 hU0 hU1 hS0 (le_max_left S T)
      hT0 (le_max_right S T) (seg S hS0 hS1) (seg T hT0 hT1)

/-- Every member of the projective family retains the genuine posterior ODE
integral equation. -/
theorem PreterminalPosteriorCharacteristic.integralEquation
    {kappa c : ℝ} {z0 : ℝ × ℝ}
    (hc : 0 < c) (characteristic : PreterminalPosteriorCharacteristic kappa c z0)
    {T t : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1) (ht : t ∈ Icc (0 : ℝ) T) :
    (characteristic.segment T hT0 hT1).curve t = z0 +
      ∫ u in (0 : ℝ)..t,
        VPSP.RadialTwistPositiveNoiseVelocity.posteriorVelocity kappa c u
          ((characteristic.segment T hT0 hT1).curve u) := by
  exact (characteristic.segment T hT0 hT1).integralEquation hc hT1 ht

/-- A canonical horizon strictly between a physical preterminal time and the
terminal time. -/
def preterminalHorizon (t : ℝ) : ℝ := (t + 1) / 2

theorem le_preterminalHorizon {t : ℝ} (ht1 : t < 1) :
    t ≤ preterminalHorizon t := by
  unfold preterminalHorizon
  linarith

theorem preterminalHorizon_lt_one {t : ℝ} (ht1 : t < 1) :
    preterminalHorizon t < 1 := by
  unfold preterminalHorizon
  linarith

theorem preterminalHorizon_nonneg {t : ℝ} (ht0 : 0 ≤ t) :
    0 ≤ preterminalHorizon t := by
  unfold preterminalHorizon
  linarith

/-- A single representative curve on the physical preterminal domain.  Values
outside `[0,1)` are deliberately fixed to the initial point and carry no ODE
claim. -/
def PreterminalPosteriorCharacteristic.curve
    {kappa c : ℝ} {z0 : ℝ × ℝ}
    (characteristic : PreterminalPosteriorCharacteristic kappa c z0)
    (t : ℝ) : ℝ × ℝ :=
  if ht : t ∈ Ico (0 : ℝ) 1 then
    (characteristic.segment (preterminalHorizon t)
      (preterminalHorizon_nonneg ht.1)
      (preterminalHorizon_lt_one ht.2)).curve t
  else z0

/-- The single representative agrees with every compact segment on its full
domain.  This is the key independence-of-horizon statement needed by later
terminal estimates. -/
theorem PreterminalPosteriorCharacteristic.curve_eq_segment
    {kappa c : ℝ} {z0 : ℝ × ℝ}
    (characteristic : PreterminalPosteriorCharacteristic kappa c z0)
    {T t : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1) (ht : t ∈ Icc (0 : ℝ) T) :
    characteristic.curve t =
      (characteristic.segment T hT0 hT1).curve t := by
  have ht1 : t < 1 := ht.2.trans_lt hT1
  have htPhysical : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, ht1⟩
  rw [PreterminalPosteriorCharacteristic.curve, dif_pos htPhysical]
  exact characteristic.compatible
    (preterminalHorizon_nonneg ht.1) (preterminalHorizon_lt_one ht1)
    hT0 hT1
    ⟨ht.1, le_min (le_preterminalHorizon ht1) ht.2⟩

theorem PreterminalPosteriorCharacteristic.curve_zero
    {kappa c : ℝ} {z0 : ℝ × ℝ}
    (characteristic : PreterminalPosteriorCharacteristic kappa c z0) :
    characteristic.curve 0 = z0 := by
  have hzero := characteristic.curve_eq_segment
    (T := 0) (t := 0) le_rfl zero_lt_one ⟨le_rfl, le_rfl⟩
  exact hzero.trans (characteristic.segment 0 le_rfl zero_lt_one).initial

/-- The single representative satisfies the genuine posterior integral
equation at every physical preterminal time. -/
theorem PreterminalPosteriorCharacteristic.curve_integralEquation
    {kappa c : ℝ} {z0 : ℝ × ℝ}
    (hc : 0 < c)
    (characteristic : PreterminalPosteriorCharacteristic kappa c z0)
    {T t : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1) (ht : t ∈ Icc (0 : ℝ) T) :
    characteristic.curve t = z0 +
      ∫ u in (0 : ℝ)..t,
        VPSP.RadialTwistPositiveNoiseVelocity.posteriorVelocity kappa c u
          (characteristic.curve u) := by
  rw [characteristic.curve_eq_segment hT0 hT1 ht]
  rw [(characteristic.segment T hT0 hT1).integralEquation hc hT1 ht]
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le ht.1] at hu
  change VPSP.RadialTwistPositiveNoiseVelocity.posteriorVelocity kappa c u
      ((characteristic.segment T hT0 hT1).curve u) =
    VPSP.RadialTwistPositiveNoiseVelocity.posteriorVelocity kappa c u
      (characteristic.curve u)
  rw [characteristic.curve_eq_segment hT0 hT1
    ⟨hu.1, hu.2.trans ht.2⟩]

/-- Compact-preterminal uniqueness makes the coherent family unique on every
compact interval, independently of the classical choices used to build it. -/
theorem eqOn_segment
    {kappa c : ℝ} {z0 : ℝ × ℝ}
    (hkappa : 0 < kappa) (hc : 0 < c) (hc1 : c < 1)
    (first second : PreterminalPosteriorCharacteristic kappa c z0)
    {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1) :
    EqOn (first.segment T hT0 hT1).curve (second.segment T hT0 hT1).curve
      (Icc (0 : ℝ) T) := by
  simpa using ForwardPosteriorSegment.eqOn_common_interval
    hkappa hc hc1 hT0 hT1 hT0 le_rfl hT0 le_rfl
      (first.segment T hT0 hT1) (second.segment T hT0 hT1)

/-- The induced single preterminal curve is canonical on `[0,1)`. -/
theorem eqOn_curve_preterminal
    {kappa c : ℝ} {z0 : ℝ × ℝ}
    (hkappa : 0 < kappa) (hc : 0 < c) (hc1 : c < 1)
    (first second : PreterminalPosteriorCharacteristic kappa c z0) :
    EqOn first.curve second.curve (Ico (0 : ℝ) 1) := by
  intro t ht
  let T := preterminalHorizon t
  have hT0 : 0 ≤ T := preterminalHorizon_nonneg ht.1
  have hT1 : T < 1 := preterminalHorizon_lt_one ht.2
  have htT : t ∈ Icc (0 : ℝ) T := ⟨ht.1, le_preterminalHorizon ht.2⟩
  rw [first.curve_eq_segment hT0 hT1 htT,
    second.curve_eq_segment hT0 hT1 htT]
  exact eqOn_segment hkappa hc hc1 first second hT0 hT1 htT

end

end VPSP.RadialTwistPosteriorPreterminalCharacteristic

#print axioms VPSP.RadialTwistPosteriorPreterminalCharacteristic.exists_preterminalPosteriorCharacteristic
#print axioms VPSP.RadialTwistPosteriorPreterminalCharacteristic.PreterminalPosteriorCharacteristic.integralEquation
#print axioms VPSP.RadialTwistPosteriorPreterminalCharacteristic.PreterminalPosteriorCharacteristic.curve_eq_segment
#print axioms VPSP.RadialTwistPosteriorPreterminalCharacteristic.PreterminalPosteriorCharacteristic.curve_integralEquation
#print axioms VPSP.RadialTwistPosteriorPreterminalCharacteristic.eqOn_segment
#print axioms VPSP.RadialTwistPosteriorPreterminalCharacteristic.eqOn_curve_preterminal
