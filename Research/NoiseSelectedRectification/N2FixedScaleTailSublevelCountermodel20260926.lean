import Research.NoiseSelectedRectification.N2ActualSelectedTailPriorMass20260926
import Mathlib.Probability.Distributions.Geometric

/-! Fixed-threshold tail mass decay does not imply a uniform rank-one
residual-sublevel tail constant. The countermodel is a geometric probability
measure on pairwise-disjoint singleton cells, with residual scale matching
the singleton mass. -/

namespace VPSP.N2FixedScaleTailSublevelCountermodel20260926

open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal
open VPSP.N2ActualSelectedTailPriorMass20260926

noncomputable section

def halfParameter : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

theorem halfParameter_ne_zero : halfParameter ≠ 0 := by
  intro h
  have hv := congrArg Subtype.val h
  norm_num [halfParameter] at hv

def counterPrior : Measure ℕ := geometricMeasure halfParameter

instance : IsProbabilityMeasure counterPrior := by
  unfold counterPrior
  infer_instance

def counterCell (n : ℕ) : Set ℕ := {n}

def counterResidual (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

theorem counterCell_pairwise :
    Pairwise (Function.onFun Disjoint counterCell) := by
  intro n m hne
  change Disjoint ({n} : Set ℕ) {m}
  exact disjoint_singleton.mpr hne

theorem counterTail_mass_tendsto_zero :
    Tendsto (fun N => counterPrior (allocatedTail counterCell N))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
  exact measure_allocatedTail_tendsto_zero counterPrior counterCell
    (fun n => MeasurableSet.singleton n) counterCell_pairwise

theorem counter_singleton_real_mass (n : ℕ) :
    counterPrior.real {n} = counterResidual n / 2 := by
  rw [counterPrior, geometricMeasure_real_singleton halfParameter_ne_zero]
  norm_num [halfParameter, counterResidual, div_eq_mul_inv]

theorem counter_singleton_subset_sublevel_tail (N : ℕ) :
    ({N} : Set ℕ) ⊆
      allocatedTail counterCell N ∩ {n | counterResidual n ≤ counterResidual N} := by
  intro n hn
  have h : n = N := by simpa using hn
  subst n
  constructor
  · exact mem_iUnion₂.mpr ⟨N, le_refl N, by simp [counterCell]⟩
  · change counterResidual N ≤ counterResidual N
    exact le_refl _

/-- Any purported uniform rank-one sublevel constants on these literal
physical tails are bounded below by `1/2` at every index, hence cannot
tend to zero. -/
theorem no_vanishing_rankOne_tail_sublevel_constants
    (C : ℕ → ℝ)
    (hvolume : ∀ (N : ℕ) (t : ℝ), 0 < t → t ≤ 1 →
      counterPrior.real
        (allocatedTail counterCell N ∩ {n | counterResidual n ≤ t}) ≤ C N * t) :
    ¬ Tendsto C atTop (𝓝 0) := by
  have hClower : ∀ N, (1 / 2 : ℝ) ≤ C N := by
    intro N
    have htpos : 0 < counterResidual N := by
      unfold counterResidual
      positivity
    have htone : counterResidual N ≤ 1 := by
      unfold counterResidual
      exact pow_le_one₀ (by norm_num) (by norm_num)
    have hsing : counterResidual N / 2 ≤
        counterPrior.real
          (allocatedTail counterCell N ∩
            {n | counterResidual n ≤ counterResidual N}) := by
      rw [← counter_singleton_real_mass N]
      exact measureReal_mono (counter_singleton_subset_sublevel_tail N)
        (measure_ne_top counterPrior _)
    have h := (hsing.trans (hvolume N (counterResidual N) htpos htone))
    nlinarith
  intro hC
  have hsmall : ∀ᶠ N : ℕ in atTop, C N < 1 / 2 :=
    hC.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨N, hN⟩ := hsmall.exists
  exact (not_lt_of_ge (hClower N)) hN

end
end VPSP.N2FixedScaleTailSublevelCountermodel20260926

#print axioms VPSP.N2FixedScaleTailSublevelCountermodel20260926.counterTail_mass_tendsto_zero
#print axioms VPSP.N2FixedScaleTailSublevelCountermodel20260926.no_vanishing_rankOne_tail_sublevel_constants
