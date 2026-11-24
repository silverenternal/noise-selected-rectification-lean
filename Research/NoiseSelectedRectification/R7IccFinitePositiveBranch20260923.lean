import Research.NoiseSelectedRectification.R7FinitePositiveBranchMap20260923

/-!
# Finite positive square-coordinate windows

The positive square coordinate has a genuine finite `Measure.map` statement on
closed windows bounded away from the origin.  This module supplies the two
finiteness hypotheses required by `R7FinitePositiveBranchMap`; it makes no
claim for the unbounded or origin-touching window.
-/

namespace VPSP.R7IccFinitePositiveBranch20260923

open MeasureTheory Set
open VPSP.R7FinitePositiveBranchMap20260923
open VPSP.R7ScalarSquareGaussianCoordinate20260923
noncomputable section

lemma source_Icc_subset (a b : ℝ) (hb : 0 ≤ b) :
    Ioi (0 : ℝ) ∩ squareMap ⁻¹' Icc a b ⊆ Icc 0 (Real.sqrt b) := by
  intro x hx
  rcases hx with ⟨hxpos, hxa, hxb⟩
  constructor
  · exact le_of_lt hxpos
  · apply (Real.le_sqrt (le_of_lt hxpos) hb).mpr
    exact hxb

lemma source_Icc_ne_top (a b : ℝ) (hb : 0 ≤ b) :
    source (Icc a b) Set.univ ≠ (⊤ : ENNReal) := by
  rw [source, Measure.restrict_apply_univ]
  apply ne_of_lt
  apply lt_of_le_of_lt (measure_mono (source_Icc_subset a b hb))
  exact (isCompact_Icc.measure_lt_top)

lemma jacobian_le_on_Icc {a b t : ℝ} (ha : 0 < a)
    (ht : t ∈ Icc a b) :
    squareCoordinateJacobian t ≤ squareCoordinateJacobian a := by
  unfold squareCoordinateJacobian
  have hpos : 0 < 2 * Real.sqrt a := by positivity
  have hle : 2 * Real.sqrt a ≤ 2 * Real.sqrt t :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.1) (by norm_num)
  simpa only [one_div] using (one_div_le_one_div_of_le hpos hle)

lemma bounded_indicator_jacobian_Icc (a b : ℝ) (ha : 0 < a) :
    ∃ c : NNReal, ∀ t : ℝ,
      (Icc a b).indicator (fun t => ENNReal.ofReal (squareCoordinateJacobian t)) t ≤ c := by
  let c : NNReal := ⟨squareCoordinateJacobian a, by
    unfold squareCoordinateJacobian
    positivity⟩
  refine ⟨c, ?_⟩
  intro t
  by_cases ht : t ∈ Icc a b
  · rw [indicator_of_mem ht]
    rw [ENNReal.coe_nnreal_eq]
    change ENNReal.ofReal (squareCoordinateJacobian t) ≤
      ENNReal.ofReal (squareCoordinateJacobian a)
    exact ENNReal.ofReal_le_ofReal (jacobian_le_on_Icc ha ht)
  · simp only [Set.indicator, ht, ↓reduceIte]
    exact bot_le

lemma target_Icc_ne_top (a b : ℝ) (ha : 0 < a) :
    target (Icc a b) Set.univ ≠ (⊤ : ENNReal) := by
  rw [target, Measure.restrict_apply_univ]
  rw [← Measure.restrict_apply_univ]
  rw [restrict_withDensity measurableSet_Icc]
  rw [← withDensity_indicator measurableSet_Icc]
  rcases bounded_indicator_jacobian_Icc a b ha with ⟨c, hbound⟩
  have hfinite : (∫⁻ t : ℝ,
      (Icc a b).indicator (fun t => ENNReal.ofReal (squareCoordinateJacobian t)) t ∂volume) ≠ (⊤ : ENNReal) := by
    apply ne_of_lt
    calc
      ∫⁻ t : ℝ, (Icc a b).indicator
          (fun t => ENNReal.ofReal (squareCoordinateJacobian t)) t ∂volume ≤
          ∫⁻ t : ℝ, (Icc a b).indicator (fun _ => (c : ENNReal)) t ∂volume := by
            apply lintegral_mono
            intro t
            by_cases ht : t ∈ Icc a b
            · simpa only [Set.indicator_of_mem ht] using hbound t
            · simp [Set.indicator, ht]
      _ = (c : ENNReal) * volume (Icc a b) :=
            lintegral_indicator_const measurableSet_Icc c
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top isCompact_Icc.measure_lt_top
  exact (isFiniteMeasure_withDensity hfinite).measure_univ_lt_top.ne


/-- The positive square map is a true measure pushforward on every closed
window `Icc a b` separated from the singular origin. -/
theorem map_square_source_Icc_eq_target (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Measure.map squareMap (source (Icc a b)) = target (Icc a b) := by
  apply map_square_eq_target_of_finite (Icc a b) measurableSet_Icc
  · exact source_Icc_ne_top a b (le_trans (le_of_lt ha) hab)
  · exact target_Icc_ne_top a b ha

end
end VPSP.R7IccFinitePositiveBranch20260923

#print axioms VPSP.R7IccFinitePositiveBranch20260923.source_Icc_ne_top
#print axioms VPSP.R7IccFinitePositiveBranch20260923.target_Icc_ne_top
#print axioms VPSP.R7IccFinitePositiveBranch20260923.map_square_source_Icc_eq_target
