import Research.NoiseSelectedRectification.N2ActualSliceLocalFiniteDomination20260926

/-!
# Finite heads with nonuniform local physical transport constants

An actual zero-slice has a finite area constant on each sufficiently small
owned ball, but the constants need not be bounded over a countable atlas.
The correct tail hypothesis is summability of the *weighted* source budget
`C i * sourceBudget i`.  This atom gives the resulting common physical head
for every noise parameter without inserting a fictitious global constant.
-/

namespace VPSP.N2VariableLocalConstantTail20260926

open MeasureTheory Set Metric
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2ActualFullRectangleDCT VPSP.P2ActualInverseTangentJacobian
open VPSP.P2ActualTangentSliceArea
open VPSP.P2ActualWeightedSliceArea
open VPSP.N2ActualSliceLocalFiniteDomination20260926

noncomputable section

/-- The actual F-derived zero slices admit a countable family of finite local
area constants. No supremum of these constants is assumed finite. -/
theorem exists_indexed_actualZeroSlice_local_finite_constants
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι → ι) (x : ι → NSRSAmbient d)
    (hx : ∀ i, x i ∈ data.stratum (alpha i)) :
    ∃ r : ι → ℝ, ∃ C : ι → ℝ≥0∞,
      (∀ i, 0 < r i ∧ C i ≠ ∞) ∧
      ∀ i,
        let p0 := euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) (x i) (x i)
        let n := Module.finrank ℝ
          (fderiv ℝ (derivativeRangeResidual data.forward (x i)) (x i)).toLinearMap.ker
        ∀ cell ⊆ closedBall p0.snd (r i), MeasurableSet cell →
          ∀ w : NSRSAmbient d → ℝ≥0∞, Measurable w →
            (∫⁻ z in actualZeroSlice data hclean (x i) '' cell, w z
                ∂Measure.euclideanHausdorffMeasure n) ≤
              C i * (∫⁻ t in cell, w (actualZeroSlice data hclean (x i) t)
                ∂Measure.euclideanHausdorffMeasure n) := by
  have hlocal (i : ι) :=
    exists_actualZeroSlice_local_finite_image_integral_bound
      data hclean howner (alpha i) (hx i)
  choose r hr C hC hbound using hlocal
  exact ⟨r, C, fun i => ⟨hr i, hC i⟩, hbound⟩

/-- A countable family of finite local transport constants needs only its
weighted owner budget to be finite. The same head works for every parameter. -/
theorem exists_finset_uniform_physical_tail_of_variable_local_constants
    {ι A : Type*} [Countable ι]
    (C sourceBudget : ι → ℝ≥0∞)
    (physicalMass : A → ι → ℝ≥0∞)
    (hweighted : (∑' i, C i * sourceBudget i) ≠ ∞)
    (hlocal : ∀ a i, physicalMass a i ≤ C i * sourceBudget i)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ head : Finset ι, ∀ a,
      (∑' i : {i // i ∉ head}, physicalMass a (i : ι)) < δ := by
  have htendsto := ENNReal.tendsto_tsum_compl_atTop_zero hweighted
  obtain ⟨head, hhead⟩ := (tendsto_order.1 htendsto).2 δ hδ |>.exists
  refine ⟨head, fun a => ?_⟩
  apply lt_of_le_of_lt ?_ hhead
  exact ENNReal.tsum_le_tsum (fun i => hlocal a (i : ι))

end
end VPSP.N2VariableLocalConstantTail20260926

#print axioms VPSP.N2VariableLocalConstantTail20260926.exists_finset_uniform_physical_tail_of_variable_local_constants
#print axioms VPSP.N2VariableLocalConstantTail20260926.exists_indexed_actualZeroSlice_local_finite_constants
