import Research.NoiseSelectedRectification.G1_2FiniteAreaWeightedError20260919

/-!
# Finite weighted assembly error

This module packages the one- and two-channel truncation estimates into a
finite-family statement.  It is still a measure-level result: each channel
retains its own explicit `ENNReal` tsum assembly and finiteness hypothesis.
-/

namespace VPSP.G1_2FiniteAreaWeightedAssembly20260919

open MeasureTheory Set
open Filter Topology
open scoped ENNReal BigOperators

noncomputable section

/-- A finite nonnegative weighted collection of finite-area assemblies has
arbitrarily small total real truncation error, eventually in the common range
parameter. -/
theorem finite_weighted_error_eventually_lt
    {ι : Type*} (s : Finset ι)
    (assembled : ι → ℝ≥0∞) (contribution : ι → ℕ → ℝ≥0∞)
    (hassembly : ∀ i, assembled i = ∑' n, contribution i n)
    (hfinite : ∀ i, assembled i ≠ ∞)
    (weight : ι → ℝ) (hweight : ∀ i, 0 ≤ weight i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (∑ i ∈ s, weight i * (assembled i).toReal) -
          (∑ i ∈ s, weight i *
            (∑ n ∈ Finset.range N, contribution i n).toReal) < ε := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty =>
      simp [hε]
  | @insert a s ha ih =>
      have hεhalf : 0 < ε / 2 := by linarith
      have ha' :=
        VPSP.G1_2FiniteAreaWeightedError20260919.range_subfamily_toReal_eventually_weighted_error_lt
          (assembled a) (contribution a) (hassembly a) (hfinite a)
          (weight a) (hweight a) hεhalf
      have hs' := ih hεhalf
      filter_upwards [ha', hs'] with N hNa hNs
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      linarith

/-- The same finite weighted truncation error is nonnegative at every range.
This makes the preceding eventual upper bound a genuine two-sided error
control once combined with `abs_of_nonneg`. -/
theorem finite_weighted_error_nonneg
    {ι : Type*} (s : Finset ι)
    (assembled : ι → ℝ≥0∞) (contribution : ι → ℕ → ℝ≥0∞)
    (hassembly : ∀ i, assembled i = ∑' n, contribution i n)
    (hfinite : ∀ i, assembled i ≠ ∞)
    (weight : ι → ℝ) (hweight : ∀ i, 0 ≤ weight i) (N : ℕ) :
    0 ≤
      (∑ i ∈ s, weight i * (assembled i).toReal) -
        (∑ i ∈ s, weight i *
          (∑ n ∈ Finset.range N, contribution i n).toReal) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_nonneg
  intro i hi
  simpa [mul_sub] using
    mul_nonneg (hweight i)
      (VPSP.G1_2FiniteAreaRealError20260919.range_subfamily_toReal_error_nonneg
        (assembled i) (contribution i) (hassembly i) (hfinite i) N)

end
end VPSP.G1_2FiniteAreaWeightedAssembly20260919

#print axioms VPSP.G1_2FiniteAreaWeightedAssembly20260919.finite_weighted_error_eventually_lt
#print axioms VPSP.G1_2FiniteAreaWeightedAssembly20260919.finite_weighted_error_nonneg
