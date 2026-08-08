import Research.NoiseSelectedRectification.RadialTwistPosteriorLocalCharacteristic

/-!
# Actual posterior local characteristics from an arbitrary restart time

Continuation cannot patch a theorem that only starts at time zero.  This file
repeats the concrete Picard construction for the shifted field
`u ↦ posteriorVelocity κ c (s+u)`, with `0 ≤ s < T < 1`.  It exports a positive
relative-time solution and its derivative equation.  No global no-escape or
endpoint statement is asserted.
-/

namespace VPSP.RadialTwistPosteriorLocalRestartCharacteristic

open Set Metric Topology
open scoped NNReal
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorVelocityCompactCylinder
open VPSP.RadialTwistPosteriorVelocityParameterContinuity
open VPSP.RadialTwistPosteriorDenominatorParameterContinuity
open VPSP.RadialTwistPosteriorLocalCharacteristic

noncomputable section

/-- From every physical preterminal restart time and every initial state
strictly inside an observation ball, the actual shifted posterior field has a
genuine positive-time local solution. -/
theorem exists_actual_posterior_local_restart_characteristic
    {κ c s T R : ℝ} {z0 : ℝ × ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1)
    (hs0 : 0 ≤ s) (hsT : s < T) (hT1 : T < 1)
    (hz0 : ‖z0‖ < R) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T - s ∧ ∃ β : ℝ → ℝ × ℝ,
      β 0 = z0 ∧ ∀ u ∈ Icc (0 : ℝ) τ,
        HasDerivWithinAt β
          (posteriorVelocity κ c (s + u) (β u)) (Icc (0 : ℝ) τ) u := by
  have hT0 : 0 ≤ T := hs0.trans (le_of_lt hsT)
  have hR : 0 ≤ R := (norm_nonneg z0).trans hz0.le
  obtain ⟨m, hm, hnorm, hlipschitz⟩ :=
    exists_floor_actual_posteriorVelocity_bounds
      (κ := κ) (c₀ := c) (c₁ := c) hc le_rfl hc1 hT0 hT1 hR
  let a : ℝ≥0 := Real.toNNReal (R - ‖z0‖)
  let L : ℝ≥0 := compactNumeratorNormNNReal c T R / m
  let K : ℝ≥0 := compactNumeratorLipschitzNNReal c T R / m +
    compactNumeratorNormNNReal c T R *
      compactDenominatorLipschitzNNReal c T R / (m * m)
  let τ : ℝ := min (T - s) ((a : ℝ) / ((L : ℝ) + 1))
  have hgap : 0 < T - s := sub_pos.mpr hsT
  have haReal : 0 < (a : ℝ) := by
    rw [Real.coe_toNNReal]
    · exact sub_pos.mpr hz0
    · exact (sub_pos.mpr hz0).le
  have hbudget := explicit_picard_time_budget (L := L) hgap haReal
  have hτpos : 0 < τ := hbudget.1
  have hτgap : τ ≤ T - s := hbudget.2.1
  have hLτ : (L : ℝ) * τ ≤ (a : ℝ) := hbudget.2.2
  have hzero : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτpos.le⟩
  have hcMem : c ∈ Icc c c := ⟨le_rfl, le_rfl⟩
  have hsubset : closedBall z0 (a : ℝ) ⊆ closedBall 0 R := by
    rw [Real.coe_toNNReal _ (sub_pos.mpr hz0).le]
    exact closedBall_margin_subset
  have hpl : IsPicardLindelof
      (fun u z => posteriorVelocity κ c (s + u) z)
      (⟨0, hzero⟩ : Icc 0 τ) z0 a 0 L K := by
    refine
      { lipschitzOnWith := ?_
        continuousOn := ?_
        norm_le := ?_
        mul_max_le := ?_ }
    · intro u hu
      have htime : s + u ∈ Icc (0 : ℝ) T := by
        constructor
        · linarith [hu.1]
        · linarith [hu.2, hτgap]
      exact (hlipschitz c hcMem (s + u) htime).mono hsubset
    · intro z hz u hu
      have htime1 : s + u < 1 := by
        have : s + u ≤ T := by linarith [hu.2, hτgap]
        exact this.trans_lt hT1
      have hjoint := parameterizedPosteriorVelocity_continuousAt
        (κ := κ) (p := (c, (s + u, z))) hc htime1
      have houter : ContinuousAt
          (fun q : ℝ × (ℝ × ℝ) => ((c, q) :
            VPSP.RadialTwistPosteriorVelocityParameterContinuity.PosteriorParameter))
          (s + u, z) := by
        fun_prop
      have hpair : ContinuousAt
          (fun q : ℝ × (ℝ × ℝ) => posteriorVelocity κ c q.1 q.2)
          (s + u, z) := by
        exact hjoint.comp houter
      have hinner : ContinuousAt (fun q : ℝ => (q, z)) (s + u) := by
        fun_prop
      have hcomp : ContinuousAt
          ((fun q : ℝ × (ℝ × ℝ) => posteriorVelocity κ c q.1 q.2) ∘
            fun q : ℝ => (q, z)) (s + u) :=
        ContinuousAt.comp_of_eq hpair hinner rfl
      have hslice : ContinuousAt
          (fun q : ℝ => posteriorVelocity κ c q z) (s + u) := by
        apply hcomp.congr_of_eventuallyEq
        filter_upwards with q
        rfl
      have hadd : ContinuousAt (fun v : ℝ => s + v) u := by fun_prop
      exact (hslice.comp hadd).continuousWithinAt
    · intro u hu z hz
      have htime : s + u ∈ Icc (0 : ℝ) T := by
        constructor
        · linarith [hu.1]
        · linarith [hu.2, hτgap]
      exact hnorm c hcMem (s + u) htime z (hsubset hz)
    · change (L : ℝ) * max (τ - 0) (0 - 0) ≤ (a : ℝ) - 0
      simpa [max_eq_left hτpos.le] using hLτ
  obtain ⟨β, hβ0, hβderiv⟩ :=
    IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ hpl
  exact ⟨τ, hτpos, hτgap, β, hβ0, hβderiv⟩

end

end VPSP.RadialTwistPosteriorLocalRestartCharacteristic

#print axioms VPSP.RadialTwistPosteriorLocalRestartCharacteristic.exists_actual_posterior_local_restart_characteristic
