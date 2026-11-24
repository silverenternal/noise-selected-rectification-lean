import Research.NoiseSelectedRectification.N2GenericRetractionCommonFrameTail20260927

/-! An abstract integrable field and source-side retraction geometry do not
force the physical normal small-ball estimate: an atomic physical normal
marginal already violates the rank-one estimate. This does not instantiate
the project-specific geometric `G_q` formula. -/

namespace VPSP.N2GenericNormalSmallBallAtomObstruction20260927

open MeasureTheory
open scoped ENNReal

/-- A common product frame can have exact zero-section retraction with unit
metric error on every source cell, independently of its normal marginal. -/
theorem universal_source_has_exact_retraction
    (p : ℝ × ℝ) :
    (0, p.2) ∈ (Set.univ : Set (ℝ × ℝ)) ∧
      (0, p.2).1 = (0 : ℝ) ∧
      dist p (0, p.2) ≤ dist p.1 (0 : ℝ) := by
  refine ⟨Set.mem_univ _, rfl, ?_⟩
  simp [Prod.dist_eq]

/-- A point mass at the zero normal coordinate has no uniform rank-one
small-ball coefficient. -/
theorem dirac_zero_has_no_rank_one_small_ball :
    ¬ ∃ D : ℝ, 0 ≤ D ∧
      ∀ radius : ℝ, 0 < radius →
        (Measure.dirac (0 : ℝ)) (Metric.ball 0 radius) ≤
          ENNReal.ofReal (D * radius) := by
  rintro ⟨D, hD, hbound⟩
  let radius := 1 / (D + 1)
  have hden : 0 < D + 1 := by linarith
  have hradius : 0 < radius := div_pos one_pos hden
  have hDmul : 0 ≤ D * radius := mul_nonneg hD hradius.le
  have hDlt : D * radius < 1 := by
    dsimp [radius]
    calc
      D * (1 / (D + 1)) = D / (D + 1) := by ring
      _ < 1 := (div_lt_iff₀ hden).2 (by linarith)
  have hmass : (Measure.dirac (0 : ℝ)) (Metric.ball 0 radius) = 1 := by
    simp [Metric.mem_ball, hradius]
  have h := hbound radius hradius
  rw [hmass] at h
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simp only [ENNReal.toReal_one, ENNReal.toReal_ofReal hDmul] at hreal
  linarith

/-- The zero field is integrable for the point mass used above. Hence an
abstract field-integrability assumption alone cannot exclude it. -/
theorem zero_intrinsic_field_integrable_for_dirac :
    Integrable (fun _ : ℝ => (0 : ℝ)) (Measure.dirac (0 : ℝ)) := by
  simp

end VPSP.N2GenericNormalSmallBallAtomObstruction20260927

#print axioms VPSP.N2GenericNormalSmallBallAtomObstruction20260927.universal_source_has_exact_retraction
#print axioms VPSP.N2GenericNormalSmallBallAtomObstruction20260927.dirac_zero_has_no_rank_one_small_ball
#print axioms VPSP.N2GenericNormalSmallBallAtomObstruction20260927.zero_intrinsic_field_integrable_for_dirac
