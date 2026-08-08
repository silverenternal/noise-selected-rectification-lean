import Research.NoiseSelectedRectification.PreterminalBorelWeakContinuity

/-!
# Time integrability of nonlinear weak pairings

The weak continuity equation is only usable as an absolutely-continuous law
identity when its scalar time derivative is genuinely interval integrable.
This file obtains that fact from the already proved product-space integrability
of the raw pairing, and then transfers it on a physical compact strip to the
explicit preterminal Borel field by the fixed-time calibrated identity.

No joint measurable version of the raw `condExp` implementation is selected
or used here.
-/

namespace VPSP.PreterminalWeakTimeIntegrability

open MeasureTheory Set
open VPSP.LawBasedOUEnergy
open VPSP.ConditionalVelocityContinuityEquation
open VPSP.PreterminalBorelWeakContinuity

noncomputable section

/-- Absolute continuity depends only on the values of a function on the
underlying unoriented closed interval. This small lemma is used to transport
the primitive representation obtained from the weak equation to the actual
law observable. -/
theorem absolutelyContinuousOnInterval_congr_uIcc
    {f g : ℝ → ℝ} {a b : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b) (hfg : EqOn f g (uIcc a b)) :
    AbsolutelyContinuousOnInterval f a b := by
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, hcontrol⟩ := hg ε hε
  refine ⟨δ, hδ, ?_⟩
  intro E hE hlength
  rcases hE with ⟨hendpoints, hdisjoint⟩
  have hbound := hcontrol E ⟨hendpoints, hdisjoint⟩ hlength
  convert hbound using 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [hfg (hendpoints i hi).1, hfg (hendpoints i hi).2]

namespace BoundedC1Test

/-- The scalar raw velocity pairing after the Gaussian sample integral. -/
def rawPairingIntegral (φ : VPSP.ConditionalVelocityContinuityEquation.BoundedC1Test)
    (κ c r : ℝ) : ℝ :=
  ∫ ω : Sample, φ.rawPairing κ c r ω ∂sampleMeasure

/-- Product integrability controls the time integral of the sample-integrated
raw pairing on every compact interval. -/
theorem intervalIntegrable_rawPairingIntegral
    (φ : VPSP.ConditionalVelocityContinuityEquation.BoundedC1Test)
    (κ c s t : ℝ) :
    IntervalIntegrable (rawPairingIntegral φ κ c) volume s t := by
  letI : IsFiniteMeasure sampleMeasure := by infer_instance
  rw [intervalIntegrable_iff]
  have hprod := φ.integrable_uncurry_rawPairing_on_interval κ c s t
  have hnorm : Integrable (fun r : ℝ =>
      ∫ ω : Sample, ‖φ.rawPairing κ c r ω‖ ∂sampleMeasure)
      (volume.restrict (uIoc s t)) :=
    hprod.integral_norm_prod_left
  have hmeas : AEStronglyMeasurable (rawPairingIntegral φ κ c)
      (volume.restrict (uIoc s t)) := by
    have hstrong : StronglyMeasurable
        (Function.uncurry (fun r ω => φ.rawPairing κ c r ω)) :=
      (φ.continuous_uncurry_rawPairing κ c).stronglyMeasurable
    exact hstrong.integral_prod_right'.aestronglyMeasurable
  refine hnorm.mono hmeas ?_
  filter_upwards with r
  calc
    ‖rawPairingIntegral φ κ c r‖ ≤
        ∫ ω : Sample, ‖φ.rawPairing κ c r ω‖ ∂sampleMeasure := by
      exact norm_integral_le_integral_norm _
    _ ≤ ‖∫ ω : Sample, ‖φ.rawPairing κ c r ω‖ ∂sampleMeasure‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]

/-- The scalar pairing of the explicit Borel preterminal field after the
moving sample integral. -/
def preterminalPairingIntegral (φ : VPSP.ConditionalVelocityContinuityEquation.BoundedC1Test)
    (κ c T r : ℝ) : ℝ :=
  ∫ ω : Sample,
    VPSP.PreterminalBorelWeakContinuity.BoundedC1Test.preterminalPairing φ κ c T r ω ∂sampleMeasure

/-- The law observable tested by a bounded `C¹` function. -/
def lawTestIntegral (φ : VPSP.ConditionalVelocityContinuityEquation.BoundedC1Test)
    (κ c r : ℝ) : ℝ :=
  ∫ ω : Sample, φ.toFun (observation κ c r ω) ∂sampleMeasure

/-- On a physical compact strip, the calibrated explicit field has the same
interval-integrable scalar pairing as raw displacement. -/
theorem intervalIntegrable_preterminalPairingIntegral
    (φ : VPSP.ConditionalVelocityContinuityEquation.BoundedC1Test)
    {κ c T s t : ℝ} (hc : 0 < c) (hT : T < 1)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (preterminalPairingIntegral φ κ c T) volume s t := by
  rw [intervalIntegrable_iff]
  apply (integrableOn_congr_fun ?_ measurableSet_uIoc).mp
    ((intervalIntegrable_rawPairingIntegral φ κ c s t).def')
  intro r hr
  have hr_strip : r ∈ Icc 0 T := by
    rcases le_total s t with hst | hts
    · rw [uIoc_of_le hst] at hr
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2, hr.1, hr.2]
    · rw [uIoc_of_ge hts] at hr
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2, hr.1, hr.2]
  exact VPSP.PreterminalBorelWeakContinuity.BoundedC1Test.integral_rawPairing_eq_preterminalPairing
    φ hc hT hr_strip

/-- The tested observation law is absolutely continuous on every physical
compact preterminal interval. Its primitive is driven by the interval-
integrable pairing of the explicit Borel posterior field. -/
theorem absolutelyContinuousOnInterval_lawTestIntegral
    (φ : VPSP.ConditionalVelocityContinuityEquation.BoundedC1Test)
    {κ c T : ℝ} (hc : 0 < c) (hT0 : 0 ≤ T) (hT : T < 1) :
    AbsolutelyContinuousOnInterval (lawTestIntegral φ κ c) 0 T := by
  have hintegrable := intervalIntegrable_preterminalPairingIntegral (κ := κ) φ hc hT
    (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT0⟩)
    (show T ∈ Icc 0 T from ⟨hT0, le_rfl⟩)
  have hprimitive : AbsolutelyContinuousOnInterval
      (fun r : ℝ => ∫ q in 0..r, preterminalPairingIntegral φ κ c T q) 0 T := by
    apply hintegrable.absolutelyContinuousOnInterval_intervalIntegral
    rw [uIcc_of_le hT0]
    exact ⟨le_rfl, hT0⟩
  have hconstant : AbsolutelyContinuousOnInterval
      (fun _ : ℝ => lawTestIntegral φ κ c 0) 0 T := by
    rw [absolutelyContinuousOnInterval_iff]
    intro ε hε
    refine ⟨1, zero_lt_one, ?_⟩
    intro E _ _
    simpa using hε
  have hsum : AbsolutelyContinuousOnInterval
      (fun r : ℝ => lawTestIntegral φ κ c 0 +
        ∫ q in 0..r, preterminalPairingIntegral φ κ c T q) 0 T := by
    change AbsolutelyContinuousOnInterval
      ((fun _ : ℝ => lawTestIntegral φ κ c 0) +
        fun r : ℝ => ∫ q in 0..r, preterminalPairingIntegral φ κ c T q) 0 T
    exact hconstant.add hprimitive
  apply absolutelyContinuousOnInterval_congr_uIcc hsum
  intro r hr
  rw [uIcc_of_le hT0] at hr
  have hweak := VPSP.PreterminalBorelWeakContinuity.BoundedC1Test.boundedC1_weak_continuity_equation_preterminal
    (κ := κ) φ hc hT
      (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT0⟩) hr
  change lawTestIntegral φ κ c r - lawTestIntegral φ κ c 0 =
    ∫ q in 0..r, preterminalPairingIntegral φ κ c T q at hweak
  change lawTestIntegral φ κ c r = lawTestIntegral φ κ c 0 +
    ∫ q in 0..r, preterminalPairingIntegral φ κ c T q
  linarith

end BoundedC1Test

end

end VPSP.PreterminalWeakTimeIntegrability

#print axioms
  VPSP.PreterminalWeakTimeIntegrability.BoundedC1Test.intervalIntegrable_rawPairingIntegral
#print axioms
  VPSP.PreterminalWeakTimeIntegrability.BoundedC1Test.intervalIntegrable_preterminalPairingIntegral
#print axioms
  VPSP.PreterminalWeakTimeIntegrability.BoundedC1Test.absolutelyContinuousOnInterval_lawTestIntegral
