import Research.NoiseSelectedRectification.N3PeriodicOriginalSelectedDiscreteCompletionBridge20260927

/-! A bounded discrete-observable consumer for the original selected completion.
The scalar root-label ℓ¹ defect plus cemetery mass controls every unit
observable on the countable label completion.  The theorem is deliberately
abstract in the two label laws: this keeps the interface honest and does not
silently infer summability of the epsilon-dependent posterior from an ℓ¹
`tendsto` statement alone.  No ambient physical-TV claim is made.
-/
namespace VPSP.N3PeriodicOriginalSelectedDiscreteObservableConsumer20260927

open Filter Topology MeasureTheory Set
open scoped BigOperators

noncomputable section

/-- A unit discrete observable sees at most the completion defect. -/
theorem abs_discrete_observable_gap_le_completion_defect
    {p a : ℕ → ℝ} {cemetery : ℝ}
    (hp : Summable p) (ha : Summable a)
    (hpa : Summable (fun i : ℕ => |p i - a i|))
    (hcem : 0 ≤ cemetery)
    (observable : ℕ → ℝ) (cemeteryObservable : ℝ)
    (hobs : ∀ i, ‖observable i‖ ≤ 1)
    (hcemObs : ‖cemeteryObservable‖ ≤ 1) :
    |(∑' i : ℕ, p i * observable i) + cemetery * cemeteryObservable -
        ∑' i : ℕ, a i * observable i| ≤
      (∑' i : ℕ, |p i - a i|) + cemetery := by
  have hpf : Summable (fun i : ℕ => p i * observable i) := by
    apply hp.norm.of_norm_bounded
    intro i
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg (p i)) (hobs i)
  have haf : Summable (fun i : ℕ => a i * observable i) := by
    apply ha.norm.of_norm_bounded
    intro i
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg (a i)) (hobs i)
  have hdiff : Summable (fun i : ℕ => (p i - a i) * observable i) := by
    apply hpa.of_norm_bounded
    intro i
    rw [norm_mul, Real.norm_eq_abs]
    simpa only [Real.norm_eq_abs] using
      (mul_le_of_le_one_right (abs_nonneg (p i - a i)) (hobs i))
  have htriangle :
      |∑' i : ℕ, (p i - a i) * observable i| ≤
        ∑' i : ℕ, |(p i - a i) * observable i| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hdiff.norm
  have hprodabs : Summable (fun i : ℕ => |(p i - a i) * observable i|) := by
    apply hpa.of_norm_bounded
    intro i
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg (p i - a i)) (hobs i)
  have hterm :
      (∑' i : ℕ, |(p i - a i) * observable i|) ≤
        ∑' i : ℕ, |p i - a i| := by
    exact Summable.tsum_le_tsum (fun i => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg (p i - a i)) (hobs i))
      hprodabs hpa
  have hcemBound : |cemetery * cemeteryObservable| ≤ cemetery := by
    rw [abs_mul]
    have hco : |cemeteryObservable| ≤ 1 := by
      simpa only [Real.norm_eq_abs] using hcemObs
    exact mul_le_of_le_one_right hcem hco
  have hid :
      (∑' i : ℕ, p i * observable i) - ∑' i : ℕ, a i * observable i =
        ∑' i : ℕ, (p i - a i) * observable i := by
    rw [← hpf.tsum_sub haf]
    apply tsum_congr
    intro i
    ring
  calc
    |(∑' i : ℕ, p i * observable i) + cemetery * cemeteryObservable -
        ∑' i : ℕ, a i * observable i| =
        |(∑' i : ℕ, (p i - a i) * observable i) +
          cemetery * cemeteryObservable| := by
      congr 1
      rw [hid]
      ring
    _ ≤ |∑' i : ℕ, (p i - a i) * observable i| +
        |cemetery * cemeteryObservable| := abs_add_le _ _
    _ ≤ (∑' i : ℕ, |(p i - a i) * observable i|) + cemetery :=
      add_le_add htriangle hcemBound
    _ ≤ (∑' i : ℕ, |p i - a i|) + cemetery := by
      simpa [add_comm] using add_le_add_left hterm cemetery

#print axioms abs_discrete_observable_gap_le_completion_defect

end
end VPSP.N3PeriodicOriginalSelectedDiscreteObservableConsumer20260927
