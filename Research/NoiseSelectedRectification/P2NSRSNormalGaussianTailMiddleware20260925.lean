import Research.NoiseSelectedRectification.P2NSRSNormalGaussianIntegrability

/-!
# Epsilon-independent noncompact normal tails

The normal-scale envelope is integrable on the whole normal fibre.  This file
extracts the exact tail statement needed after compact-head DCT: the integral
outside an integer-radius closed ball tends to zero.  The argument is purely
measure-theoretic and therefore does not identify a physical allocation cell
with a normal ball.
-/

namespace VPSP.P2NSRSNormalGaussianTailMiddleware

open Filter MeasureTheory Set Metric Topology
open VPSP.P2NSRSFibreSkeleton
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P2NSRSDerivedNormalScale

noncomputable section

/-- Every integrable real function has vanishing integral on the complement of
expanding closed balls.  The radius is integer-valued so the result is
epsilon-independent and can be used as a common normal-tail budget. -/
theorem tendsto_integral_compl_closedBall_nat_zero
    {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    [BorelSpace V] {μ : Measure V}
    {f : V → ℝ} (hf : Integrable f μ) :
    Tendsto
      (fun n : ℕ => ∫ v in (closedBall (0 : V) (n : ℝ))ᶜ, f v ∂μ)
      atTop (𝓝 0) := by
  let s : ℕ → Set V := fun n => (closedBall (0 : V) (n : ℝ))ᶜ
  have hmeas : ∀ n, MeasurableSet (s n) := by
    intro n
    exact (isClosed_closedBall.measurableSet.compl)
  have hanti : Antitone s := by
    intro i j hij
    exact compl_subset_compl.mpr (closedBall_subset_closedBall (by exact_mod_cast hij))
  have hfi : ∃ n, IntegrableOn f (s n) μ := by
    refine ⟨0, ?_⟩
    exact hf.integrableOn
  have hiEmpty : (⋂ n, s n) = (∅ : Set V) := by
    ext v
    constructor
    · intro hv
      obtain ⟨n, hn⟩ := exists_nat_gt ‖v‖
      have hvball : v ∈ closedBall (0 : V) (n : ℝ) := by
        rw [mem_closedBall, dist_zero_right]
        exact le_of_lt hn
      exact (Set.mem_iInter.mp hv n) hvball
    · simp
  have ht := tendsto_setIntegral_of_antitone (μ := μ) (f := f) hmeas hanti hfi
  simpa [s, hiEmpty] using ht

/-- The normal-scale envelope from the NSR-S residual comparison has a common
epsilon-independent tail tending to zero. -/
theorem tendsto_integral_compl_closedBall_normalScaleEnvelope_zero
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (alpha : ι)
    {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    Tendsto
      (fun n : ℕ => ∫ u in (closedBall (0 : submersionNormalSpace
        data.forward x) (n : ℝ))ᶜ,
        Real.exp (-(((derivedNormalLowerScale data x / 2) * ‖u‖) ^ 2) / 2))
      atTop (𝓝 0) := by
  apply tendsto_integral_compl_closedBall_nat_zero
    (V := submersionNormalSpace data.forward x) (μ := volume)
    (f := fun u : submersionNormalSpace data.forward x =>
      Real.exp (-(((derivedNormalLowerScale data x / 2) * ‖u‖) ^ 2) / 2))
  exact VPSP.P2NSRSNormalGaussianIntegrability.integrable_normalScaleEnvelope_volume_of_mem_stratum
    data alpha hx

end

end VPSP.P2NSRSNormalGaussianTailMiddleware

#print axioms VPSP.P2NSRSNormalGaussianTailMiddleware.tendsto_integral_compl_closedBall_nat_zero
#print axioms VPSP.P2NSRSNormalGaussianTailMiddleware.tendsto_integral_compl_closedBall_normalScaleEnvelope_zero
