import Mathlib.Analysis.ODE.ExistUnique
import Research.NoiseSelectedRectification.RadialTwistPosteriorVelocityCompactCylinder
import Research.NoiseSelectedRectification.RadialTwistPosteriorVelocityParameterContinuity

/-!
# A genuine local characteristic of the posterior velocity

For fixed physical noise and a preterminal time budget, the actual posterior
velocity has a compact-cylinder norm bound, a spatial Lipschitz constant, and
joint parameter continuity.  Starting strictly inside an observation ball,
we spend the radial margin over an explicit positive time

`τ = min T (margin / (L + 1))`.

These concrete estimates construct Mathlib's `IsPicardLindelof` structure and
then its fixed Picard curve.  No ODE existence or integral equation is assumed.
-/

namespace VPSP.RadialTwistPosteriorLocalCharacteristic

open Set Metric Topology MeasureTheory
open scoped NNReal
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorVelocityCompactCylinder
open VPSP.RadialTwistPosteriorVelocityParameterContinuity
open VPSP.RadialTwistPosteriorDenominatorParameterContinuity

noncomputable section

/-- The ball about `z0` with radius equal to its strict radial margin lies in
the ambient observation ball. -/
theorem closedBall_margin_subset
    {z0 : ℝ × ℝ} {R : ℝ} :
    closedBall z0 (R - ‖z0‖) ⊆ closedBall 0 R := by
  intro z hz
  rw [mem_closedBall, dist_eq_norm] at hz
  rw [mem_closedBall, dist_zero_right]
  calc
    ‖z‖ ≤ ‖z - z0‖ + ‖z0‖ := by
      simpa using norm_add_le (z - z0) z0
    _ ≤ (R - ‖z0‖) + ‖z0‖ := add_le_add hz le_rfl
    _ = R := sub_add_cancel _ _

/-- The explicit time budget is positive and spends no more than the spatial
margin at speed `L`. -/
theorem explicit_picard_time_budget
    {T a : ℝ} {L : ℝ≥0} (hT : 0 < T) (ha : 0 < a) :
    let τ := min T (a / ((L : ℝ) + 1))
    0 < τ ∧ τ ≤ T ∧ (L : ℝ) * τ ≤ a := by
  dsimp only
  have hden : 0 < (L : ℝ) + 1 := by positivity
  have hτ : 0 < min T (a / ((L : ℝ) + 1)) :=
    lt_min hT (div_pos ha hden)
  refine ⟨hτ, min_le_left _ _, ?_⟩
  have hright := min_le_right T (a / ((L : ℝ) + 1))
  have hmul : min T (a / ((L : ℝ) + 1)) * ((L : ℝ) + 1) ≤ a :=
    (le_div_iff₀ hden).mp hright
  have hL0 : 0 ≤ (L : ℝ) := NNReal.zero_le_coe
  nlinarith

/-- The compact numerator/denominator estimates and joint continuity
instantiate the complete Picard--Lindelöf hypothesis package for a genuine
positive local time. -/
theorem exists_actual_posteriorVelocity_isPicardLindelof
    {κ c T R : ℝ} {z0 : ℝ × ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hT0 : 0 < T) (hT1 : T < 1)
    (hz0 : ‖z0‖ < R) :
    ∃ (τ : ℝ) (hzero : (0 : ℝ) ∈ Icc 0 τ) (L K : ℝ≥0),
      0 < τ ∧ τ ≤ T ∧
        IsPicardLindelof (posteriorVelocity κ c)
          (⟨0, hzero⟩ : Icc 0 τ) z0
          (Real.toNNReal (R - ‖z0‖)) 0 L K := by
  have hR : 0 ≤ R := (norm_nonneg z0).trans hz0.le
  have hTnonneg : 0 ≤ T := hT0.le
  obtain ⟨m, hm, hnorm, hlipschitz⟩ :=
    exists_floor_actual_posteriorVelocity_bounds
      (κ := κ) (c₀ := c) (c₁ := c) hc le_rfl hc1
        hTnonneg hT1 hR
  let a : ℝ≥0 := Real.toNNReal (R - ‖z0‖)
  let L : ℝ≥0 := compactNumeratorNormNNReal c T R / m
  let K : ℝ≥0 := compactNumeratorLipschitzNNReal c T R / m +
    compactNumeratorNormNNReal c T R *
      compactDenominatorLipschitzNNReal c T R / (m * m)
  let τ : ℝ := min T ((a : ℝ) / ((L : ℝ) + 1))
  have haReal : 0 < (a : ℝ) := by
    rw [Real.coe_toNNReal]
    · exact sub_pos.mpr hz0
    · exact (sub_pos.mpr hz0).le
  have hbudget := explicit_picard_time_budget
    (L := L) hT0 haReal
  have hτpos : 0 < τ := hbudget.1
  have hτT : τ ≤ T := hbudget.2.1
  have hLτ : (L : ℝ) * τ ≤ (a : ℝ) := hbudget.2.2
  have hzero : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτpos.le⟩
  have hcMem : c ∈ Icc c c := ⟨le_rfl, le_rfl⟩
  have hsubset : closedBall z0 (a : ℝ) ⊆ closedBall 0 R := by
    rw [Real.coe_toNNReal _ (sub_pos.mpr hz0).le]
    exact closedBall_margin_subset
  have hpl : IsPicardLindelof (posteriorVelocity κ c)
      (⟨0, hzero⟩ : Icc 0 τ) z0 a 0 L K := by
    refine
      { lipschitzOnWith := ?_
        continuousOn := ?_
        norm_le := ?_
        mul_max_le := ?_ }
    · intro t ht
      have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hτT⟩
      exact (hlipschitz c hcMem t htT).mono hsubset
    · intro z hz t ht
      have ht1 : t < 1 := ht.2.trans hτT |>.trans_lt hT1
      have hjoint := parameterizedPosteriorVelocity_continuousAt
        (κ := κ) (p := (c, (t, z))) hc ht1
      have hparameter : ContinuousAt
          (fun s : ℝ => ((c, (s, z)) :
            VPSP.RadialTwistPosteriorVelocityParameterContinuity.PosteriorParameter)) t := by
        fun_prop
      have hslice : ContinuousAt (fun s : ℝ => posteriorVelocity κ c s z) t := by
        simpa [parameterizedPosteriorVelocity] using
          (ContinuousAt.comp'
            (f := fun s : ℝ => ((c, (s, z)) :
              VPSP.RadialTwistPosteriorVelocityParameterContinuity.PosteriorParameter))
            hjoint hparameter)
      exact hslice.continuousWithinAt
    · intro t ht z hz
      have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hτT⟩
      exact hnorm c hcMem t htT z (hsubset hz)
    · change (L : ℝ) * max (τ - 0) (0 - 0) ≤ (a : ℝ) - 0
      simpa [max_eq_left hτpos.le] using hLτ
  exact ⟨τ, hzero, L, K, hτpos, hτT, hpl⟩

/-- A genuine local characteristic with the exact initial value and the
actual Picard integral equation on every `t ∈ [0,τ]`. -/
theorem exists_actual_posterior_local_characteristic
    {κ c T R : ℝ} {z0 : ℝ × ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hT0 : 0 < T) (hT1 : T < 1)
    (hz0 : ‖z0‖ < R) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T ∧ ∃ α : ℝ → ℝ × ℝ,
      α 0 = z0 ∧ ∀ t ∈ Icc 0 τ,
        α t = ODE.picard (posteriorVelocity κ c) 0 z0 α t := by
  obtain ⟨τ, hzero, L, K, hτpos, hτT, hpl⟩ :=
    exists_actual_posteriorVelocity_isPicardLindelof
      hc hc1 hT0 hT1 hz0 (κ := κ)
  obtain ⟨α, hα0, hderiv⟩ :=
    IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ hpl
  refine ⟨τ, hτpos, hτT, α, ?_, ?_⟩
  · exact hα0
  · intro t ht
    have hcontinuousAlpha : ContinuousOn α (Icc 0 t) := by
      intro s hs
      have hsBig : s ∈ Icc 0 τ := ⟨hs.1, hs.2.trans ht.2⟩
      exact (hderiv s hsBig).continuousWithinAt.mono fun _ hr =>
        ⟨hr.1, hr.2.trans ht.2⟩
    have hcontinuousVelocity : ContinuousOn
        (fun s => posteriorVelocity κ c s (α s)) (Icc 0 t) := by
      intro s hs
      have hsBig : s ∈ Icc 0 τ := ⟨hs.1, hs.2.trans ht.2⟩
      have hs1 : s < 1 := hsBig.2.trans hτT |>.trans_lt hT1
      have hjoint := parameterizedPosteriorVelocity_continuousAt
        (κ := κ) (p := (c, (s, α s))) hc hs1
      have hparameter : ContinuousWithinAt
          (fun r : ℝ => ((c, (r, α r)) :
            VPSP.RadialTwistPosteriorVelocityParameterContinuity.PosteriorParameter))
          (Icc 0 t) s := by
        exact continuousWithinAt_const.prodMk
          (continuousWithinAt_id.prodMk (hcontinuousAlpha s hs))
      simpa [Function.comp_def, parameterizedPosteriorVelocity] using
        (ContinuousAt.comp_continuousWithinAt
          (f := fun r : ℝ => ((c, (r, α r)) :
            VPSP.RadialTwistPosteriorVelocityParameterContinuity.PosteriorParameter))
          hjoint hparameter)
    have hintegrable : IntervalIntegrable
        (fun s => posteriorVelocity κ c s (α s)) volume 0 t := by
      have hcontinuousVelocityU : ContinuousOn
          (fun s => posteriorVelocity κ c s (α s)) (uIcc 0 t) := by
        rwa [uIcc_of_le ht.1]
      exact hcontinuousVelocityU.intervalIntegrable
    have hintegral :
        (∫ s in (0 : ℝ)..t, posteriorVelocity κ c s (α s)) = α t - α 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
        ht.1 hcontinuousAlpha
      · intro s hs
        have hsBig : s ∈ Icc 0 τ :=
          ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have hsInterior : s ∈ Ioo 0 τ :=
          ⟨hs.1, hs.2.trans_le ht.2⟩
        exact ((hderiv s hsBig).hasDerivAt
          (Icc_mem_nhds hsInterior.1 hsInterior.2)).hasDerivWithinAt
      · exact hintegrable
    rw [ODE.picard_apply, hintegral, hα0]
    abel

end

end VPSP.RadialTwistPosteriorLocalCharacteristic

#print axioms VPSP.RadialTwistPosteriorLocalCharacteristic.explicit_picard_time_budget
#print axioms VPSP.RadialTwistPosteriorLocalCharacteristic.exists_actual_posteriorVelocity_isPicardLindelof
#print axioms VPSP.RadialTwistPosteriorLocalCharacteristic.exists_actual_posterior_local_characteristic
