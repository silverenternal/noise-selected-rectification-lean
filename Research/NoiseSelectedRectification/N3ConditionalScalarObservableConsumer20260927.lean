import Research.NoiseSelectedRectification.N3ProfileRootLabelTotalVariation20260927

/-! A scalar observable consumer for the literal discrete conditional posterior.
It converts label-level `ℓ¹` convergence into convergence of any bounded scalar
observable.  The statement is deliberately abstract and conditional on the
summability of the signed observable series; it makes no ambient physical-TV
or generic N6 claim. -/

namespace VPSP.N3ConditionalScalarObservableConsumer20260927

open Filter Topology MeasureTheory Set

noncomputable section

/-- A bounded scalar observable is continuous under discrete `ℓ¹` convergence.
The `hseries` premise records the countable signed-series interface explicitly;
no summability is inferred from pointwise boundedness. -/
theorem bounded_scalar_observable_of_l1
    {ι : Type*} [Countable ι]
    (p : ℝ → ι → ℝ) (q φ : ι → ℝ) (C : ℝ)
    (hC : 0 ≤ C)
    (hφ : ∀ i, ‖φ i‖ ≤ C)
    (habs : ∀ ε : ℝ, Summable (fun i => |p ε i - q i|))
    (hseries : ∀ ε : ℝ, Summable (fun i => φ i * (p ε i - q i)))
    (hq : Summable (fun i => φ i * q i))
    (hL1 : Tendsto (fun ε : ℝ => ∑' i : ι, |p ε i - q i|)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun ε : ℝ => ∑' i : ι, φ i * p ε i)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑' i : ι, φ i * q i)) := by
  have hdiff : Tendsto (fun ε : ℝ => ∑' i : ι,
      φ i * (p ε i - q i)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hupper : Tendsto (fun ε : ℝ =>
        C * (∑' i : ι, |p ε i - q i|))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hL1)
    have hnorm : Tendsto (fun ε : ℝ => ‖∑' i : ι,
        φ i * (p ε i - q i)‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      apply squeeze_zero' ?_ ?_ hupper
      · exact Filter.Eventually.of_forall (fun ε => norm_nonneg _)
      filter_upwards [self_mem_nhdsWithin] with ε _
      have hscaled : Summable (fun i : ι => C * |p ε i - q i|) :=
        (habs ε).mul_left C
      have hbound : ∀ i : ι, ‖φ i * (p ε i - q i)‖ ≤
          C * |p ε i - q i| := by
        intro i
        rw [norm_mul, Real.norm_eq_abs]
        calc
          |φ i| * |p ε i - q i| ≤ C * |p ε i - q i| := by
            exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hφ i)
              (abs_nonneg _)
          _ = C * |p ε i - q i| := rfl
      calc
        ‖∑' i : ι, φ i * (p ε i - q i)‖ ≤
            ∑' i : ι, ‖φ i * (p ε i - q i)‖ := by
              exact norm_tsum_le_tsum_norm (hseries ε).norm
        _ ≤ ∑' i : ι, C * |p ε i - q i| := by
              exact (hseries ε).norm.tsum_le_tsum hbound hscaled
        _ = C * (∑' i : ι, |p ε i - q i|) := by
              rw [tsum_mul_left]
    exact (tendsto_zero_iff_norm_tendsto_zero).2 hnorm
  have heq : (fun ε : ℝ => ∑' i : ι, φ i * p ε i) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => (∑' i : ι, φ i * (p ε i - q i)) + ∑' i : ι, φ i * q i) := by
    filter_upwards [self_mem_nhdsWithin] with ε _
    rw [← (hseries ε).tsum_add hq]
    apply tsum_congr
    intro i
    ring
  have hright : Tendsto (fun ε : ℝ =>
      (∑' i : ι, φ i * (p ε i - q i)) + ∑' i : ι, φ i * q i)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑' i : ι, φ i * q i)) := by
    simpa using hdiff.add_const (∑' i : ι, φ i * q i)
  exact hright.congr' heq.symm

#print axioms bounded_scalar_observable_of_l1

end
end VPSP.N3ConditionalScalarObservableConsumer20260927
