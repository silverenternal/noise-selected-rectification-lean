import Research.NoiseSelectedRectification.GaussianScheduleSelection

/-!
# A summable positive-noise orbit which does not select zero

The persistent-noise theorem is sharp for the exact same Gaussian recurrence.
This file uses the local continuity theorem to choose every noise level below
a geometric budget, while also making the corresponding angle loss geometric.
The resulting noise is strictly positive and summable, but the angle remains
at least half of its initial value at every finite step.
-/

namespace VPSP.GaussianSummableObstruction

open GaussianAngle GaussianScheduleSelection

noncomputable def noiseBudget (step : Nat) : ℝ :=
  (1 : ℝ) / 2 / 2 ^ step

noncomputable def lossBudget (initial : ℝ) (step : Nat) : ℝ :=
  initial / 4 / 2 ^ step

theorem noiseBudget_pos (step : Nat) : 0 < noiseBudget step := by
  unfold noiseBudget
  positivity

theorem noiseBudget_le_one (step : Nat) : noiseBudget step ≤ 1 := by
  have hpowPos : (0 : ℝ) < 2 ^ step := by positivity
  have hpowOne : (1 : ℝ) ≤ 2 ^ step := one_le_pow₀ (by norm_num)
  unfold noiseBudget
  rw [div_le_one hpowPos]
  nlinarith

theorem lossBudget_pos (initial : ℝ) (hInitial : 0 < initial) (step : Nat) :
    0 < lossBudget initial step := by
  unfold lossBudget
  positivity

noncomputable def selectedNoise (θ maxNoise maxLoss : ℝ) : ℝ :=
  if h : 0 < θ ∧ θ < Real.pi ∧ 0 < maxNoise ∧ maxNoise ≤ 1 ∧ 0 < maxLoss then
    Classical.choose
      (exists_small_positive_noise_step θ maxNoise maxLoss h.1 h.2.1
        h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  else
    1 / 2

theorem selectedNoise_spec (θ maxNoise maxLoss : ℝ)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (hNoise0 : 0 < maxNoise) (hNoise1 : maxNoise ≤ 1)
    (hLoss : 0 < maxLoss) :
    0 < selectedNoise θ maxNoise maxLoss ∧
      selectedNoise θ maxNoise maxLoss < maxNoise ∧
      selectedNoise θ maxNoise maxLoss < 1 ∧
      θ - phi (radiusFromNoise (selectedNoise θ maxNoise maxLoss)) θ < maxLoss := by
  let h : 0 < θ ∧ θ < Real.pi ∧ 0 < maxNoise ∧ maxNoise ≤ 1 ∧ 0 < maxLoss :=
    ⟨hθ0, hθpi, hNoise0, hNoise1, hLoss⟩
  rw [selectedNoise, dif_pos h]
  exact Classical.choose_spec
    (exists_small_positive_noise_step θ maxNoise maxLoss hθ0 hθpi
      hNoise0 hNoise1 hLoss)

noncomputable def angleState (initial : ℝ) : Nat → ℝ
  | 0 => initial
  | step + 1 =>
      let θ := angleState initial step
      let c := selectedNoise θ (noiseBudget step) (lossBudget initial step)
      phi (radiusFromNoise c) θ

noncomputable def noiseSchedule (initial : ℝ) (step : Nat) : ℝ :=
  selectedNoise (angleState initial step) (noiseBudget step) (lossBudget initial step)

@[simp] theorem angleState_zero (initial : ℝ) : angleState initial 0 = initial := rfl

theorem angleState_succ (initial : ℝ) (step : Nat) :
    angleState initial (step + 1) =
      phi (radiusFromNoise (noiseSchedule initial step)) (angleState initial step) := by
  rfl

theorem angleState_in_domain (initial : ℝ)
    (hInitial0 : 0 < initial) (hInitialPi : initial < Real.pi) :
    ∀ step, 0 < angleState initial step ∧ angleState initial step < Real.pi := by
  intro step
  induction step with
  | zero => simpa using And.intro hInitial0 hInitialPi
  | succ step inductionHypothesis =>
      have hspec := selectedNoise_spec
        (angleState initial step) (noiseBudget step) (lossBudget initial step)
        inductionHypothesis.1 inductionHypothesis.2
        (noiseBudget_pos step) (noiseBudget_le_one step)
        (lossBudget_pos initial hInitial0 step)
      rw [angleState_succ]
      have hcontract := phi_strict_contraction
        (radiusFromNoise (noiseSchedule initial step)) (angleState initial step) ⟨
          radiusFromNoise_pos _ hspec.2.2.1,
          radiusFromNoise_lt_one _ hspec.1,
          inductionHypothesis.1,
          inductionHypothesis.2
        ⟩
      exact ⟨hcontract.1, hcontract.2.trans inductionHypothesis.2⟩

theorem noiseSchedule_spec (initial : ℝ)
    (hInitial0 : 0 < initial) (hInitialPi : initial < Real.pi) (step : Nat) :
    0 < noiseSchedule initial step ∧
      noiseSchedule initial step < noiseBudget step ∧
      noiseSchedule initial step < 1 ∧
      angleState initial step - angleState initial (step + 1) < lossBudget initial step := by
  have hstate := angleState_in_domain initial hInitial0 hInitialPi step
  have hspec := selectedNoise_spec
    (angleState initial step) (noiseBudget step) (lossBudget initial step)
    hstate.1 hstate.2 (noiseBudget_pos step) (noiseBudget_le_one step)
    (lossBudget_pos initial hInitial0 step)
  simpa only [noiseSchedule, angleState_succ] using hspec

theorem summable_noiseBudget : Summable noiseBudget := by
  change Summable (fun step : Nat => (1 : ℝ) / 2 / 2 ^ step)
  exact summable_geometric_two' (1 : ℝ)

theorem summable_noiseSchedule (initial : ℝ)
    (hInitial0 : 0 < initial) (hInitialPi : initial < Real.pi) :
    Summable (noiseSchedule initial) := by
  exact Summable.of_nonneg_of_le
    (fun step => (noiseSchedule_spec initial hInitial0 hInitialPi step).1.le)
    (fun step => (noiseSchedule_spec initial hInitial0 hInitialPi step).2.1.le)
    summable_noiseBudget

theorem noiseSchedule_tendsto_zero (initial : ℝ)
    (hInitial0 : 0 < initial) (hInitialPi : initial < Real.pi) :
    Filter.Tendsto (noiseSchedule initial) Filter.atTop (nhds 0) :=
  (summable_noiseSchedule initial hInitial0 hInitialPi).tendsto_atTop_zero

theorem hasSum_lossBudget (initial : ℝ) :
    HasSum (lossBudget initial) (initial / 2) := by
  change HasSum (fun step : Nat => initial / 4 / 2 ^ step) (initial / 2)
  convert hasSum_geometric_two' (initial / 2) using 1
  funext step
  ring

theorem partial_lossBudget_le_half (initial : ℝ) (hInitial0 : 0 < initial) (steps : Nat) :
    ∑ index ∈ Finset.range steps, lossBudget initial index ≤ initial / 2 := by
  have hsum := hasSum_lossBudget initial
  calc
    ∑ index ∈ Finset.range steps, lossBudget initial index ≤
        ∑' index : Nat, lossBudget initial index := by
      exact hsum.summable.sum_le_tsum (Finset.range steps)
        (fun index _ => (lossBudget_pos initial hInitial0 index).le)
    _ = initial / 2 := hsum.tsum_eq

theorem angleState_ge_half (initial : ℝ)
    (hInitial0 : 0 < initial) (hInitialPi : initial < Real.pi) :
    ∀ step, initial / 2 ≤ angleState initial step := by
  intro step
  have htel := VPSP.weighted_loss_telescopes
    (angleState initial) (lossBudget initial) 1
    (fun index => by
      simpa only [one_mul] using
        (noiseSchedule_spec initial hInitial0 hInitialPi index).2.2.2.le) step
  have hbudget := partial_lossBudget_le_half initial hInitial0 step
  simp only [angleState_zero, one_mul] at htel
  linarith

noncomputable def summableNonselectingOrbit (initial : ℝ)
    (hInitial0 : 0 < initial) (hInitialPi : initial < Real.pi) : Orbit where
  state := angleState initial
  noise := noiseSchedule initial
  initial_pos := by simpa using hInitial0
  initial_lt_pi := by simpa using hInitialPi
  noise_pos := fun step => (noiseSchedule_spec initial hInitial0 hInitialPi step).1
  noise_lt_one := fun step => (noiseSchedule_spec initial hInitial0 hInitialPi step).2.2.1
  recurrence := angleState_succ initial

/-- The nonsummability condition in the positive selection theorem is sharp:
the exact Gaussian recurrence admits a strictly positive summable schedule
whose orbit stays uniformly away from the Brenier angle zero. -/
theorem exists_summable_nonselecting_orbit (initial : ℝ)
    (hInitial0 : 0 < initial) (hInitialPi : initial < Real.pi) :
    ∃ orbit : Orbit,
      Summable orbit.noise ∧
      Filter.Tendsto orbit.noise Filter.atTop (nhds 0) ∧
      (∀ step, 0 < orbit.noise step) ∧
      (∀ step, initial / 2 ≤ orbit.state step) := by
  refine ⟨summableNonselectingOrbit initial hInitial0 hInitialPi,
    summable_noiseSchedule initial hInitial0 hInitialPi,
    noiseSchedule_tendsto_zero initial hInitial0 hInitialPi, ?_, ?_⟩
  · intro step
    exact (noiseSchedule_spec initial hInitial0 hInitialPi step).1
  · exact angleState_ge_half initial hInitial0 hInitialPi

end VPSP.GaussianSummableObstruction

#print axioms VPSP.GaussianSummableObstruction.selectedNoise_spec
#print axioms VPSP.GaussianSummableObstruction.angleState_in_domain
#print axioms VPSP.GaussianSummableObstruction.summable_noiseSchedule
#print axioms VPSP.GaussianSummableObstruction.noiseSchedule_tendsto_zero
#print axioms VPSP.GaussianSummableObstruction.angleState_ge_half
#print axioms VPSP.GaussianSummableObstruction.exists_summable_nonselecting_orbit
