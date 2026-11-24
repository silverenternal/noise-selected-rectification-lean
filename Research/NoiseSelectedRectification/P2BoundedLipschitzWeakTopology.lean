import Research.NoiseSelectedRectification.P1StratifiedTaggedPosteriorLaw
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The project's unit-BL convergence implies weak convergence of probability
measures. This is a topology interface, conditional on BL convergence; it
supplies none of the general NSR-S geometric hypotheses. -/

namespace VPSP.P2BoundedLipschitzWeakTopology

open Filter Topology MeasureTheory
open VPSP.P1StratifiedTaggedPosteriorLaw

noncomputable section

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- Every bounded Lipschitz real test admits a positive normalization into the
project's unit test class. -/
theorem exists_positive_unit_normalization
    (f : X → ℝ) (hbounded : ∃ C : ℝ, ∀ x y, dist (f x) (f y) ≤ C)
    (hlip : ∃ L, LipschitzWith L f) :
    ∃ M : ℝ, 0 < M ∧ IsUnitBoundedLipschitz (fun x => f x / M) := by
  obtain ⟨L, hL⟩ := hlip
  let g : BoundedContinuousFunction X ℝ := ⟨⟨f, hL.continuous⟩, hbounded⟩
  let M : ℝ := ‖g‖ + (L : ℝ) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hnorm : ‖g‖ ≤ M := by dsimp [M]; linarith [L.coe_nonneg]
  have hLM : (L : ℝ) ≤ M := by dsimp [M]; linarith [norm_nonneg g]
  refine ⟨M, hM, ?_, ?_⟩
  · intro x
    rw [norm_div, Real.norm_eq_abs M, abs_of_pos hM]
    exact (div_le_one hM).mpr ((g.norm_coe_le_norm x).trans hnorm)
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rw [← sub_div, abs_div, abs_of_pos hM]
    apply (div_le_iff₀ hM).mpr
    calc
      |f x - f y| ≤ (L : ℝ) * dist x y := hL.dist_le_mul x y
      _ ≤ M * dist x y := mul_le_mul_of_nonneg_right hLM dist_nonneg
      _ = dist x y * M := mul_comm _ _

/-- Unit-BL integral convergence has the usual weak-probability topological
meaning. The source hypothesis remains a genuine measure-law limit. -/
theorem probabilityMeasure_tendsto_of_boundedLipschitzConverges
    (law : ℝ → ProbabilityMeasure X) (limitLaw : ProbabilityMeasure X)
    (hBL : BoundedLipschitzConverges
      (fun epsilon => (law epsilon : Measure X)) (limitLaw : Measure X)) :
    Tendsto law (𝓝[>] (0 : ℝ)) (𝓝 limitLaw) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hbounded hlip
  obtain ⟨M, hM, htest⟩ := exists_positive_unit_normalization f hbounded hlip
  have h := (hBL (fun x => f x / M) htest).const_mul M
  have hintegral (mu : Measure X) :
      M * (∫ x, f x / M ∂mu) = ∫ x, f x ∂mu := by
    rw [← integral_const_mul]
    congr 1
    funext x
    field_simp [ne_of_gt hM]
  simpa only [hintegral] using h

/-- The unit-test project definition and Mathlib's weak probability topology
are equivalent on the existing positive-noise filter. -/
theorem probabilityMeasure_tendsto_iff_boundedLipschitzConverges
    (law : ℝ → ProbabilityMeasure X) (limitLaw : ProbabilityMeasure X) :
    Tendsto law (𝓝[>] (0 : ℝ)) (𝓝 limitLaw) ↔
      BoundedLipschitzConverges
        (fun epsilon => (law epsilon : Measure X)) (limitLaw : Measure X) := by
  refine ⟨?_, probabilityMeasure_tendsto_of_boundedLipschitzConverges law limitLaw⟩
  intro h test htest
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mp h test
  · refine ⟨2, fun x y => ?_⟩
    calc
      dist (test x) (test y) ≤ ‖test x‖ + ‖test y‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 := by linarith [htest.1 x, htest.1 y]
  · exact ⟨1, htest.2⟩

end

end VPSP.P2BoundedLipschitzWeakTopology

#print axioms VPSP.P2BoundedLipschitzWeakTopology.exists_positive_unit_normalization
#print axioms VPSP.P2BoundedLipschitzWeakTopology.probabilityMeasure_tendsto_of_boundedLipschitzConverges

#print axioms VPSP.P2BoundedLipschitzWeakTopology.probabilityMeasure_tendsto_iff_boundedLipschitzConverges
