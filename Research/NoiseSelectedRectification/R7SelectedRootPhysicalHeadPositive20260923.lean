import Research.NoiseSelectedRectification.R7SelectedRootPhysicalHeadCandidate20260923
namespace VPSP.R7SelectedRootPhysicalHeadPositive20260923
open MeasureTheory Set
open scoped ENNReal
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7SelectedRootPhysicalHeadCandidate20260923
noncomputable section

lemma volume_prod_head_rectangle_pos {T : ℕ → ℝ} {n : ℕ} (hT : 0 < T n) :
    0 < (volume.prod volume) (Ioo (0:ℝ) (Real.sqrt (T n)) ×ˢ Ioo (0:ℝ) 1) := by
  rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  simp only [sub_zero]
  exact ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.2 hT)))
    (ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 1)))

lemma head_rectangle_subset {T : ℕ → ℝ} {n : ℕ} (hT : 0 < T n) :
    Ioo (0:ℝ) (Real.sqrt (T n)) ×ˢ Ioo (0:ℝ) 1 ⊆ r7SelectedRootPhysicalHead T n := by
  rintro ⟨x,y⟩ hmem
  change (0 < x ∧ x < Real.sqrt (T n)) ∧ 0 < y ∧ y < 1 at hmem
  rcases hmem with ⟨⟨hx0, hxsqrt⟩, hy0, hy1⟩
  constructor
  · positivity
  · have hsqrt : (Real.sqrt (T n)) ^ 2 = T n := by
      rw [Real.sq_sqrt (le_of_lt hT)]
    nlinarith

lemma r7SelectedRootPhysicalRawHeadMass_pos
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) (hT : 0 < T n) :
    0 < r7SelectedRootPhysicalRawHeadMass L beta T n := by
  let R : Set (ℝ × ℝ) := Ioo (0:ℝ) (Real.sqrt (T n)) ×ˢ Ioo (0:ℝ) 1
  have hRmeas : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ioo
  have hRsub : R ⊆ r7SelectedRootPhysicalHead T n := head_rectangle_subset hT
  have hRpos : 0 < scalarPhysicalRawMeasure L beta R := by
    unfold scalarPhysicalRawMeasure scalarPhysicalReferenceMeasure
    rw [withDensity_apply _ hRmeas]
    rw [setLIntegral_pos_iff ((measurable_scalarPhysicalRawDensity L beta).ennreal_ofReal)]
    apply lt_of_lt_of_le (volume_prod_head_rectangle_pos hT)
    apply measure_mono
    intro z hz
    constructor
    · rw [Function.mem_support]
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (scalarPhysicalRawDensity_pos L beta z))
    · exact hz
  exact lt_of_lt_of_le hRpos (measure_mono hRsub)
end
end VPSP.R7SelectedRootPhysicalHeadPositive20260923

#print axioms VPSP.R7SelectedRootPhysicalHeadPositive20260923.volume_prod_head_rectangle_pos
#print axioms VPSP.R7SelectedRootPhysicalHeadPositive20260923.head_rectangle_subset
#print axioms VPSP.R7SelectedRootPhysicalHeadPositive20260923.r7SelectedRootPhysicalRawHeadMass_pos
