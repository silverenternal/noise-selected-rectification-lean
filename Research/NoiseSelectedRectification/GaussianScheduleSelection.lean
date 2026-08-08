import Research.NoiseSelectedRectification.GaussianAngle
import Research.NoiseSelectedRectification.ScheduleSelection

/-!
# Sharp persistent selection for the Gaussian spectral recurrence

The one-step analytic estimate in `GaussianAngle` is composed here with the
abstract telescoping theorem.  Unlike a generic contraction argument, every
decrement is paid for by the physical smoothing budget and the state-dependent
spectral gap `sin θ`.
-/

namespace VPSP.GaussianScheduleSelection

open GaussianAngle

/-- An exact scalar block of the smoothed Gaussian rectification recurrence. -/
structure Orbit where
  state : Nat → ℝ
  noise : Nat → ℝ
  initial_pos : 0 < state 0
  initial_lt_pi : state 0 < Real.pi
  noise_pos : ∀ step, 0 < noise step
  noise_lt_one : ∀ step, noise step < 1
  recurrence : ∀ step,
    state (step + 1) = phi (radiusFromNoise (noise step)) (state step)

theorem Orbit.state_pos_and_le_initial (orbit : Orbit) :
    ∀ step, 0 < orbit.state step ∧ orbit.state step ≤ orbit.state 0 := by
  intro step
  induction step with
  | zero => exact ⟨orbit.initial_pos, le_rfl⟩
  | succ step inductionHypothesis =>
      have hltPi : orbit.state step < Real.pi :=
        inductionHypothesis.2.trans_lt orbit.initial_lt_pi
      rw [orbit.recurrence step]
      have hcontract := phi_strict_contraction _ _ ⟨
        radiusFromNoise_pos _ (orbit.noise_lt_one step),
        radiusFromNoise_lt_one _ (orbit.noise_pos step),
        inductionHypothesis.1,
        hltPi
      ⟩
      exact ⟨hcontract.1, hcontract.2.le.trans inductionHypothesis.2⟩

theorem Orbit.state_pos (orbit : Orbit) (step : Nat) :
    0 < orbit.state step := (orbit.state_pos_and_le_initial step).1

theorem Orbit.state_le_initial (orbit : Orbit) (step : Nat) :
    orbit.state step ≤ orbit.state 0 := (orbit.state_pos_and_le_initial step).2

theorem Orbit.state_lt_pi (orbit : Orbit) (step : Nat) :
    orbit.state step < Real.pi :=
  (orbit.state_le_initial step).trans_lt orbit.initial_lt_pi

theorem Orbit.step_lt (orbit : Orbit) (step : Nat) :
    orbit.state (step + 1) < orbit.state step := by
  rw [orbit.recurrence step]
  exact (phi_strict_contraction _ _ ⟨
    radiusFromNoise_pos _ (orbit.noise_lt_one step),
    radiusFromNoise_lt_one _ (orbit.noise_pos step),
    orbit.state_pos step,
    orbit.state_lt_pi step
  ⟩).2

theorem Orbit.antitone (orbit : Orbit) : Antitone orbit.state :=
  antitone_nat_of_succ_le fun step => (orbit.step_lt step).le

/-- Sine has a positive uniform floor on every closed subinterval strictly
inside `(0,π)`.  Concavity makes the endpoint minimum the exact elementary
certificate. -/
theorem sin_min_endpoint_le {floor ceiling x : ℝ}
    (hfloor0 : 0 ≤ floor) (hfloor : floor ≤ x)
    (hx : x ≤ ceiling) (hceiling : ceiling ≤ Real.pi) :
    min (Real.sin floor) (Real.sin ceiling) ≤ Real.sin x := by
  exact strictConcaveOn_sin_Icc.concaveOn.min_le_of_mem_Icc
    ⟨hfloor0, hfloor.trans (hx.trans hceiling)⟩
    ⟨hfloor0.trans (hfloor.trans hx), hceiling⟩ ⟨hfloor, hx⟩

theorem Orbit.decrement (orbit : Orbit) (step : Nat) :
    orbit.noise step * Real.sin (orbit.state step) / 4 ≤
      orbit.state step - orbit.state (step + 1) := by
  rw [orbit.recurrence step]
  exact phi_noise_gap_lower_bound _ _
    (orbit.noise_pos step) (orbit.noise_lt_one step).le
    (orbit.state_pos step) (orbit.state_lt_pi step)

theorem Orbit.uniformDecrementAwayFromZero (orbit : Orbit) :
    VPSP.HasUniformDecrementAwayFromZero orbit.state orbit.noise := by
  intro floor hfloor0
  by_cases hfloorInitial : floor < orbit.state 0
  · let rate := min (Real.sin floor) (Real.sin (orbit.state 0)) / 4
    have hsinFloor : 0 < Real.sin floor :=
      Real.sin_pos_of_pos_of_lt_pi hfloor0 (hfloorInitial.trans orbit.initial_lt_pi)
    have hsinInitial : 0 < Real.sin (orbit.state 0) :=
      Real.sin_pos_of_pos_of_lt_pi orbit.initial_pos orbit.initial_lt_pi
    have hrate : 0 < rate := by
      dsimp [rate]
      positivity
    refine ⟨rate, hrate, ?_⟩
    intro step hfloor
    have hsinBound : min (Real.sin floor) (Real.sin (orbit.state 0)) ≤
        Real.sin (orbit.state step) :=
      sin_min_endpoint_le hfloor0.le hfloor (orbit.state_le_initial step)
        orbit.initial_lt_pi.le
    have hdec := orbit.decrement step
    dsimp [rate]
    nlinarith [mul_le_mul_of_nonneg_left hsinBound (orbit.noise_pos step).le]
  · let rate := Real.sin (orbit.state 0) / 4
    have hsinInitial : 0 < Real.sin (orbit.state 0) :=
      Real.sin_pos_of_pos_of_lt_pi orbit.initial_pos orbit.initial_lt_pi
    have hrate : 0 < rate := by
      dsimp [rate]
      positivity
    refine ⟨rate, hrate, ?_⟩
    intro step hfloor
    have hstateEq : orbit.state step = orbit.state 0 := by
      apply le_antisymm (orbit.state_le_initial step)
      exact (le_of_not_gt hfloorInitial).trans hfloor
    have hdec := orbit.decrement step
    dsimp [rate]
    rw [hstateEq] at hdec ⊢
    nlinarith

/-- Nonsummable positive smoothing selects the Brenier block (`θ=0`) along
the full sequence, not just along a best iterate. -/
theorem persistent_noise_selects_zero (orbit : Orbit)
    (persistent : VPSP.HasUnboundedTailMass orbit.noise) :
    Filter.Tendsto orbit.state Filter.atTop (nhds 0) := by
  exact VPSP.antitone_persistent_decrement_tendsto_zero
    orbit.state orbit.noise
    (fun step => (orbit.state_pos step).le)
    orbit.antitone persistent orbit.uniformDecrementAwayFromZero

/-- On the exact Gaussian rectification orbit, the familiar practical
condition that positive noise budgets are not summable already supplies the
tail-persistence hypothesis.  Thus no independent ``every tail has mass``
condition is hidden in the selection theorem. -/
theorem nonsummable_noise_selects_zero (orbit : Orbit)
    (hnonsummable : ¬ Summable orbit.noise) :
    Filter.Tendsto orbit.state Filter.atTop (nhds 0) := by
  apply persistent_noise_selects_zero orbit
  exact VPSP.hasUnboundedTailMass_of_not_summable orbit.noise
    (fun step => (orbit.noise_pos step).le) hnonsummable

/-- At every nonzero spectral state, the next exact rectification can be made
arbitrarily close to the identity step while using strictly positive noise.
This is the local ingredient for the matching summable-budget obstruction. -/
theorem exists_small_positive_noise_step (θ maxNoise maxLoss : ℝ)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (hnoise : 0 < maxNoise) (hnoiseOne : maxNoise ≤ 1)
    (hloss : 0 < maxLoss) :
    ∃ c, 0 < c ∧ c < maxNoise ∧ c < 1 ∧
      θ - phi (radiusFromNoise c) θ < maxLoss := by
  have hevent :
      {c : ℝ | dist (phi (radiusFromNoise c) θ) θ < maxLoss} ∈ nhds 0 :=
    (Metric.tendsto_nhds.mp (tendsto_phi_radius_zero θ hθ0 hθpi)) maxLoss hloss
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hevent
  let c := min δ maxNoise / 2
  have hc0 : 0 < c := by
    dsimp [c]
    exact half_pos (lt_min hδ hnoise)
  have hcδ : c < δ := by
    dsimp [c]
    have hminLe : min δ maxNoise ≤ δ := min_le_left _ _
    nlinarith [lt_min hδ hnoise]
  have hcNoise : c < maxNoise := by
    dsimp [c]
    have hminLe : min δ maxNoise ≤ maxNoise := min_le_right _ _
    nlinarith [lt_min hδ hnoise]
  have hcOne : c < 1 := hcNoise.trans_le hnoiseOne
  have hcBall : c ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    simpa [abs_of_pos hc0] using hcδ
  have hdist := hball hcBall
  refine ⟨c, hc0, hcNoise, hcOne, ?_⟩
  rw [Set.mem_setOf_eq, Real.dist_eq] at hdist
  exact lt_of_le_of_lt (le_abs_self (θ - phi (radiusFromNoise c) θ)) (by
    simpa [abs_sub_comm] using hdist)

/-! ## Finite spectral products

An orthogonal Gaussian endpoint decomposes into real `+1`, `-1`, and planar
rotation blocks.  The following product theorem makes the dimension-free
part explicit: every finite family of nontrivial rotation blocks is selected
by the same persistent schedule.
-/

theorem finite_spectral_blocks_select_zero {d : Nat}
    (orbit : Fin (d + 1) → Orbit)
    (sharedNoise : ∀ block, (orbit block).noise = (orbit 0).noise)
    (persistent : VPSP.HasUnboundedTailMass (orbit 0).noise) :
    ∀ block, Filter.Tendsto (orbit block).state Filter.atTop (nhds 0) := by
  intro block
  apply persistent_noise_selects_zero (orbit block)
  simpa [sharedNoise block] using persistent

end VPSP.GaussianScheduleSelection

#print axioms VPSP.GaussianScheduleSelection.sin_min_endpoint_le
#print axioms VPSP.GaussianScheduleSelection.Orbit.decrement
#print axioms VPSP.GaussianScheduleSelection.Orbit.uniformDecrementAwayFromZero
#print axioms VPSP.GaussianScheduleSelection.persistent_noise_selects_zero
#print axioms VPSP.GaussianScheduleSelection.nonsummable_noise_selects_zero
#print axioms VPSP.GaussianScheduleSelection.exists_small_positive_noise_step
#print axioms VPSP.GaussianScheduleSelection.finite_spectral_blocks_select_zero
