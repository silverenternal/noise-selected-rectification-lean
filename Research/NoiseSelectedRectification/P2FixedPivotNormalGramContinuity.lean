import Research.NoiseSelectedRectification.P2NSRSPivotNormalScale

namespace VPSP.P2FixedPivotNormalGramContinuity

open VPSP.P1GeneralBorelOrthonormalNormalFrame
open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P1MeasurableNormalCoordinates
open VPSP.P2NSRSPivotNormalScale
open VPSP.P1RectangularNormalGram
open VPSP.P1FiniteDimensionalSubmersionNormal
open InnerProductSpace

noncomputable section

variable {d m : ℕ} (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (hf : ContDiff ℝ 1 f) (I : Finset (Fin m))

theorem gramSchmidt_ne_zero_iff_mem_pivot
    (x : normalPivotCell f I) (i : Fin m) :
    gramSchmidt ℝ (rawNormalCoordinates f x) i ≠ 0 ↔ i ∈ I := by
  have h := mem_activeNormalPivotSet_iff f x i
  rw [x.property] at h
  simpa [borelOrthonormalNormalFrame, gramSchmidtNormed,
    smul_eq_zero, inv_eq_zero, norm_eq_zero] using h.symm

include hf in
theorem continuous_gramSchmidt_on_pivot (i : Fin m) :
    Continuous (fun x : normalPivotCell f I => gramSchmidt ℝ (rawNormalCoordinates f x) i) := by
  induction i using Fin.strong_induction_on with
  | h i ih =>
    have hraw : Continuous (fun x : normalPivotCell f I => rawNormalCoordinates f x i) :=
      (continuous_euclideanNormalCoordinateVector f hf i).comp continuous_subtype_val
    have hformula : (fun x : normalPivotCell f I => gramSchmidt ℝ (rawNormalCoordinates f x) i) =
        fun x : normalPivotCell f I => rawNormalCoordinates f x i - ∑ j ∈ Finset.Iio i,
          (inner ℝ (gramSchmidt ℝ (rawNormalCoordinates f x) j) (rawNormalCoordinates f x i) /
            ‖gramSchmidt ℝ (rawNormalCoordinates f x) j‖ ^ 2) •
              gramSchmidt ℝ (rawNormalCoordinates f x) j := by
      funext x
      rw [gramSchmidt_def]
      simp only [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq]
    rw [hformula]
    apply hraw.sub
    apply continuous_finsetSum
    intro j hj
    by_cases hactive : j ∈ I
    · have hprev := ih j (Finset.mem_Iio.mp hj)
      apply ((hprev.inner hraw).div (hprev.norm.pow 2) ?_).smul hprev
      intro x
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr
        ((gramSchmidt_ne_zero_iff_mem_pivot f I x j).mpr hactive))
    · have hzero : ∀ x : normalPivotCell f I,
          gramSchmidt ℝ (rawNormalCoordinates f x) j = 0 := by
        intro x
        by_contra hne
        exact hactive ((gramSchmidt_ne_zero_iff_mem_pivot f I x j).mp hne)
      simp only [hzero, smul_zero]
      exact continuous_const

include hf in
theorem continuous_borelNormalFrame_on_pivot (i : Fin m) :
    Continuous (fun x : normalPivotCell f I => borelOrthonormalNormalFrame f x i) := by
  by_cases hactive : i ∈ I
  · have hg := continuous_gramSchmidt_on_pivot f hf I i
    change Continuous (fun x : normalPivotCell f I =>
      ‖gramSchmidt ℝ (rawNormalCoordinates f x) i‖⁻¹ •
        gramSchmidt ℝ (rawNormalCoordinates f x) i)
    exact (hg.norm.inv₀ (fun x => norm_ne_zero_iff.mpr
      ((gramSchmidt_ne_zero_iff_mem_pivot f I x i).mpr hactive))).smul hg
  · have hz : ∀ x : normalPivotCell f I, borelOrthonormalNormalFrame f x i = 0 := by
      intro x
      apply Classical.byContradiction
      intro hne
      have hi := (mem_activeNormalPivotSet_iff f x i).mpr hne
      rw [x.property] at hi
      exact hactive hi
    simpa only [hz] using (continuous_const : Continuous (fun _ : normalPivotCell f I => (0 : EuclideanSpace ℝ (Fin d))))

include hf in
theorem continuous_pivotDerivativeCoordinate (i : {j : Fin m // j ∈ I}) :
    Continuous (fun x : normalPivotCell f I => pivotDerivativeCoordinate f I i x) := by
  exact ((hf.continuous_fderiv (by norm_num)).comp continuous_subtype_val).clm_apply
    (continuous_borelNormalFrame_on_pivot f hf I i.val)

include hf in
theorem continuous_pivotDerivativeGram :
    Continuous (fun x : normalPivotCell f I => pivotDerivativeGram f I x) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_pivotDerivativeCoordinate f hf I i).inner
    (continuous_pivotDerivativeCoordinate f hf I j)

include hf in
theorem continuous_pivotDerivativeGram_det :
    Continuous (fun x : normalPivotCell f I => (pivotDerivativeGram f I x).det) := by
  classical
  exact (continuous_pivotDerivativeGram f hf I).matrix_det

theorem liveNormalGram_eq_sqrt_pivotGram (x : normalPivotCell f I) :
    normalGramFactor (submersionNormalRestriction f x) = √((pivotDerivativeGram f I x).det) := by
  rw [← normalGram_sq_eq_pivotDerivativeGram_det_on_cell f I x x.property,
    Real.sqrt_sq_eq_abs, abs_of_nonneg (normalGramFactor_nonneg _)]

include hf in
theorem continuousOn_liveNormalGram_on_pivot :
    ContinuousOn (fun x => normalGramFactor (submersionNormalRestriction f x))
      (normalPivotCell f I) := by
  apply continuousOn_iff_continuous_restrict.mpr
  have hcont := (continuous_pivotDerivativeGram_det f hf I).sqrt
  apply hcont.congr
  intro x
  exact (liveNormalGram_eq_sqrt_pivotGram f I x).symm

/-- The actual derivative-derived NSR-S field is continuous on each fixed
pivot cell, including rank-deficient cells. -/
theorem continuousOn_dataNormalGram_on_pivot
    {ι : Type*} [Countable ι]
    (data : VPSP.P2NSRSFibreSkeleton.NSRSFibreSkeleton d m ι)
    (hclean : VPSP.P2NSRSCleanStratumCompatibility.HasCleanStratumCompatibility data)
    (J : Finset (Fin m)) :
    ContinuousOn data.normalGram (normalPivotCell data.forward J) := by
  apply (continuousOn_liveNormalGram_on_pivot data.forward
    (hclean.1.of_le (by norm_num)) J).congr
  intro x _
  exact VPSP.P2NSRSCleanStratumCompatibility.normalGram_eq_trueNormalGram data x

/-- Reciprocal continuity for the actual NSR-S normal-volume coefficient.
Nonvanishing is derived from injectivity of the canonical normal restriction. -/
theorem continuousOn_reciprocal_dataNormalGram_on_pivot
    {ι : Type*} [Countable ι]
    (data : VPSP.P2NSRSFibreSkeleton.NSRSFibreSkeleton d m ι)
    (hclean : VPSP.P2NSRSCleanStratumCompatibility.HasCleanStratumCompatibility data)
    (J : Finset (Fin m)) :
    ContinuousOn (fun x => (data.normalGram x)⁻¹) (normalPivotCell data.forward J) := by
  apply (continuousOn_dataNormalGram_on_pivot data hclean J).inv₀
  intro x _
  rw [VPSP.P2NSRSCleanStratumCompatibility.normalGram_eq_trueNormalGram data x]
  exact (normalGramFactor_submersionNormalRestriction_pos data.forward x).ne'

end
end VPSP.P2FixedPivotNormalGramContinuity

#print axioms VPSP.P2FixedPivotNormalGramContinuity.continuous_gramSchmidt_on_pivot
#print axioms VPSP.P2FixedPivotNormalGramContinuity.continuous_borelNormalFrame_on_pivot
#print axioms VPSP.P2FixedPivotNormalGramContinuity.continuous_pivotDerivativeGram_det
#print axioms VPSP.P2FixedPivotNormalGramContinuity.continuousOn_liveNormalGram_on_pivot

#print axioms VPSP.P2FixedPivotNormalGramContinuity.continuousOn_dataNormalGram_on_pivot
#print axioms VPSP.P2FixedPivotNormalGramContinuity.continuousOn_reciprocal_dataNormalGram_on_pivot
