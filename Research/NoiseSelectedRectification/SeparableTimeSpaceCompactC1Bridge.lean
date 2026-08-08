import Research.NoiseSelectedRectification.CompactlySupportedC1Bridge
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Separable time--space compact-test bridge

The preterminal weak equation is first available for a spatial test.  A
superposition theorem, however, is normally phrased against time-dependent
compact tests.  This file proves the product rule for the honest separable
class `a(t) * f(z)`: the spatial factor is any compactly-supported Euclidean
`C¹` function and the temporal factor is an explicit `C¹` scalar weight.

The proof does not differentiate a time-indexed conditional expectation.  It
uses the already calibrated Borel field, the interval-integrable spatial weak
pairing, and the Lebesgue differentiation theorem for its primitive.  This is
therefore a real extension of the M3 test class, while the density step from
separable tests to an arbitrary spacetime compact test remains a separately
stated external-analysis boundary.
-/

namespace VPSP.SeparableTimeSpaceCompactC1Bridge

open MeasureTheory Set
open VPSP.LawBasedOUEnergy
open VPSP.ConditionalVelocityContinuityEquation
open VPSP.PreterminalWeakTimeIntegrability
open VPSP.PreterminalWeakTimeIntegrability.BoundedC1Test
open VPSP.PreterminalBorelWeakContinuity.BoundedC1Test
open VPSP.CompactlySupportedC1Bridge
open VPSP.JointConditionalVelocityRepresentative

noncomputable section

/-- An explicit scalar `C¹` time weight.  It is deliberately a concrete
derivative witness rather than `deriv a` so that no a.e. representative is
hidden in the statement of the time-dependent weak equation. -/
structure C1TimeWeight where
  toFun : ℝ → ℝ
  derivative : ℝ → ℝ
  continuous_derivative : Continuous derivative
  hasDerivAt_toFun : ∀ r : ℝ, HasDerivAt toFun (derivative r) r

namespace C1TimeWeight

theorem continuous (a : C1TimeWeight) : Continuous a.toFun := by
  rw [continuous_iff_continuousAt]
  intro r
  exact (a.hasDerivAt_toFun r).continuousAt

theorem deriv_toFun (a : C1TimeWeight) (r : ℝ) : deriv a.toFun r = a.derivative r :=
  (a.hasDerivAt_toFun r).deriv

/-- A `C¹` temporal weight is absolutely continuous on every finite
interval.  The proof records its primitive explicitly, so later product
identities do not rely on an implicit regularity conversion. -/
theorem absolutelyContinuousOnInterval (a : C1TimeWeight) (s t : ℝ) :
    AbsolutelyContinuousOnInterval a.toFun s t := by
  have hprimitive : AbsolutelyContinuousOnInterval
      (fun r : ℝ => a.toFun s + ∫ q in s..r, a.derivative q) s t := by
    have hint : IntervalIntegrable a.derivative volume s t :=
      a.continuous_derivative.intervalIntegrable s t
    have hbase : AbsolutelyContinuousOnInterval
        (fun r : ℝ => ∫ q in s..r, a.derivative q) s t :=
      IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral hint (by simp)
    have hconstant : AbsolutelyContinuousOnInterval (fun _ : ℝ => a.toFun s) s t := by
      rw [absolutelyContinuousOnInterval_iff]
      intro ε hε
      refine ⟨1, zero_lt_one, ?_⟩
      intro E _ _
      simpa using hε
    change AbsolutelyContinuousOnInterval
      ((fun _ : ℝ => a.toFun s) + fun r : ℝ => ∫ q in s..r, a.derivative q) s t
    exact hconstant.add hbase
  apply VPSP.PreterminalWeakTimeIntegrability.absolutelyContinuousOnInterval_congr_uIcc
    hprimitive
  intro r hr
  change a.toFun r = a.toFun s + ∫ q in s..r, a.derivative q
  have hftc_r := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun q _ => a.hasDerivAt_toFun q)
    (a.continuous_derivative.intervalIntegrable s r)
  linarith

end C1TimeWeight

namespace BoundedC1Test

/-- The exact separated time--space weak equation.  On a physical compact
strip, the temporal derivative multiplies the tested observation law and the
spatial derivative multiplies the calibrated explicit posterior field. -/
theorem separable_time_space_weak_continuity_equation
    (a : C1TimeWeight)
    (φ : VPSP.ConditionalVelocityContinuityEquation.BoundedC1Test)
    {κ c T s t : ℝ} (hc : 0 < c) (hT : T < 1)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    a.toFun t * lawTestIntegral φ κ c t -
        a.toFun s * lawTestIntegral φ κ c s =
      ∫ r in s..t,
        a.derivative r * lawTestIntegral φ κ c r +
          a.toFun r * preterminalPairingIntegral φ κ c T r := by
  let L : ℝ → ℝ := lawTestIntegral φ κ c
  let H : ℝ → ℝ := preterminalPairingIntegral φ κ c T
  let P : ℝ → ℝ := fun r => L s + ∫ q in s..r, H q
  have hH : IntervalIntegrable H volume s t :=
    intervalIntegrable_preterminalPairingIntegral φ hc hT hs ht
  have hP : AbsolutelyContinuousOnInterval P s t := by
    have hbase : AbsolutelyContinuousOnInterval
        (fun r : ℝ => ∫ q in s..r, H q) s t :=
      IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral hH (by simp)
    have hconstant : AbsolutelyContinuousOnInterval (fun _ : ℝ => L s) s t := by
      rw [absolutelyContinuousOnInterval_iff]
      intro ε hε
      refine ⟨1, zero_lt_one, ?_⟩
      intro E _ _
      simpa using hε
    change AbsolutelyContinuousOnInterval
      ((fun _ : ℝ => L s) + fun r : ℝ => ∫ q in s..r, H q) s t
    exact hconstant.add hbase
  have ha : AbsolutelyContinuousOnInterval a.toFun s t :=
    a.absolutelyContinuousOnInterval s t
  have hPL : ∀ r ∈ uIcc s t, L r = P r := by
    intro r hr
    have hr_strip : r ∈ Icc 0 T := by
      rcases le_total s t with hst | hts
      · rw [uIcc_of_le hst] at hr
        constructor <;> linarith [hs.1, hs.2, ht.1, ht.2, hr.1, hr.2]
      · rw [uIcc_of_ge hts] at hr
        constructor <;> linarith [hs.1, hs.2, ht.1, ht.2, hr.1, hr.2]
    have hweak := boundedC1_weak_continuity_equation_preterminal
      (κ := κ) φ hc hT hs hr_strip
    change L r - L s = ∫ q in s..r, H q at hweak
    change L r = P r
    dsimp only [P]
    linarith
  have hPderiv : ∀ᵐ r, r ∈ uIcc s t → HasDerivAt P (H r) r := by
    filter_upwards [hH.ae_hasDerivAt_integral] with r hr hmem
    have hbase := hr hmem s (by simp)
    change HasDerivAt
      ((fun _ : ℝ => L s) + fun q : ℝ => ∫ u in s..q, H u) (H r) r
    simpa only [Pi.add_apply, zero_add] using (hasDerivAt_const r (L s)).add hbase
  have hproduct := ha.integral_deriv_mul_eq_sub hP
  have hintegrand :
      (∫ r in s..t,
        a.derivative r * L r + a.toFun r * H r) =
        ∫ r in s..t, deriv a.toFun r * P r + a.toFun r * deriv P r := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hPderiv] with r hderiv hrmem
    have hPLr := hPL r (uIoc_subset_uIcc hrmem)
    have haderiv := a.deriv_toFun r
    have hPderiv_r := (hderiv (uIoc_subset_uIcc hrmem)).deriv
    rw [haderiv, hPLr, hPderiv_r]
  have hsPL : L s = P s := hPL s (by simp)
  have htPL : L t = P t := hPL t (by simp)
  rw [hintegrand, hproduct, ← htPL, ← hsPL]

end BoundedC1Test

/-- The separated spacetime equation for an actual spatial compactly-
supported `C¹` test.  Bounds on the spatial factor are still derived from
compact support by `CompactlySupportedC1Bridge`; no global boundedness
assumption is added here. -/
theorem separable_time_space_compactlySupportedC1_weak_continuity_equation
    (a : C1TimeWeight) (f : Point → ℝ)
    (hf : ContDiff ℝ 1 f) (hcompact : HasCompactSupport f)
    {κ c T s t : ℝ} (hc : 0 < c) (hT : T < 1)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    a.toFun t * (∫ ω : Sample, f (observation κ c t ω) ∂sampleMeasure) -
        a.toFun s * (∫ ω : Sample, f (observation κ c s ω) ∂sampleMeasure) =
      ∫ r in s..t,
        a.derivative r * (∫ ω : Sample, f (observation κ c r ω) ∂sampleMeasure) +
          a.toFun r * (∫ ω : Sample,
            fderiv ℝ f (observation κ c r ω)
              (preterminalRepresentative κ c T (r, observation κ c r ω))
              ∂sampleMeasure) := by
  exact BoundedC1Test.separable_time_space_weak_continuity_equation a
    (boundedC1TestOfCompactSupport f hf hcompact) hc hT hs ht

end

end VPSP.SeparableTimeSpaceCompactC1Bridge

#print axioms VPSP.SeparableTimeSpaceCompactC1Bridge.C1TimeWeight.absolutelyContinuousOnInterval
#print axioms VPSP.SeparableTimeSpaceCompactC1Bridge.BoundedC1Test.separable_time_space_weak_continuity_equation
#print axioms VPSP.SeparableTimeSpaceCompactC1Bridge.separable_time_space_compactlySupportedC1_weak_continuity_equation
