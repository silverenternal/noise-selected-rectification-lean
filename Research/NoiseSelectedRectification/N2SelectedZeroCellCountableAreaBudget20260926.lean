import Research.NoiseSelectedRectification.N2SelectedCellGlobalZeroNormalArea20260926

/-! Same-allocation countable Hausdorff budget for the actual selected
zero cells at one common tangent dimension.  This controls the selected
inverse tangent Jacobian, not the N1 strict-inverse `G_q` density. -/

namespace VPSP.N2SelectedZeroCellCountableAreaBudget20260926

open Set MeasureTheory
open scoped ENNReal BigOperators
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.N2WithinCellAffineGap20260926
open VPSP.N2SelectedCellIntrinsicInverseGram20260926
open VPSP.N2SelectedCellGlobalZeroNormalArea20260926

noncomputable section

/-- The derivative area of the entire true selected zero-normal section. -/
def selectedZeroCellTangentArea
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) : ENNReal :=
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let T := selectedZeroNormalSection data hclean howner hnonescape hne n
  let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne n
    (WithLp.toLp 2 (p0.fst, t))
  let k := Module.finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
  ∫⁻ t in T, ENNReal.ofReal (fderiv ℝ f t).toLinearMap.normDet
    ∂(Measure.euclideanHausdorffMeasure k)

/-- Countable disjoint selected zero cells have no more common-dimensional
Hausdorff mass than the entire literal zero fibre.  The index set can select
one rank class without requiring all allocation cells to have equal rank. -/
theorem tsum_selected_zero_cell_hausdorff_le_zeroFibre
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (k : ℕ) (I : Set ℕ) :
    (∑' n : I, Measure.euclideanHausdorffMeasure k
      (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩
        data.zeroFibre)) ≤
      Measure.euclideanHausdorffMeasure k data.zeroFibre := by
  let cell : I → Set (NSRSAmbient d) := fun n =>
    nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩ data.zeroFibre
  have hzero : MeasurableSet data.zeroFibre := by
    rw [NSRSFibreSkeleton.zeroFibre_eq_iUnion]
    exact MeasurableSet.iUnion fun alpha => data.stratum_measurable alpha
  have hmeas : ∀ n : I, MeasurableSet (cell n) := by
    intro n
    exact (measurableSet_nearLevelCanonicalAllocatedCell
      data hclean howner hnonescape hne n).inter hzero
  have hdisj : Pairwise (Function.onFun Disjoint cell) := by
    intro n₁ n₂ hne'
    have hindices : (n₁ : ℕ) ≠ (n₂ : ℕ) := by
      intro heq
      exact hne' (Subtype.ext heq)
    exact (pairwiseDisjoint_nearLevelCanonicalAllocatedCell
      data hclean howner hnonescape hne hindices).mono
        inter_subset_left inter_subset_left
  have hsum := tsum_meas_le_meas_iUnion_of_disjoint
    (Measure.euclideanHausdorffMeasure k) hmeas hdisj
  exact hsum.trans (measure_mono (iUnion_subset fun n => inter_subset_right))

/-- Combining each true selected-image area formula with physical
disjointification gives a countable bound for the selected tangent areas in
one common dimension.  It supplies no `G_q` density comparison. -/
theorem tsum_selectedZeroCellTangentArea_le_zeroFibre
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (k : ℕ) (I : Set ℕ)
    (hdim : ∀ n : I, Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d))
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).toLinearMap.ker = k) :
    (∑' n : I, selectedZeroCellTangentArea data hclean howner hnonescape hne n) ≤
      Measure.euclideanHausdorffMeasure k data.zeroFibre := by
  calc
    (∑' n : I, selectedZeroCellTangentArea data hclean howner hnonescape hne n) =
        ∑' n : I, Measure.euclideanHausdorffMeasure k
          (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩
            data.zeroFibre) := by
      apply tsum_congr
      intro n
      have harea := selectedZeroNormalSection_physical_zero_cell_hausdorff_area
        data hclean howner hnonescape hne n
      simpa only [selectedZeroCellTangentArea, hdim n] using harea.symm
    _ ≤ Measure.euclideanHausdorffMeasure k data.zeroFibre :=
      tsum_selected_zero_cell_hausdorff_le_zeroFibre
        data hclean howner hnonescape hne k I

/-- Finite total Hausdorff mass gives a finite tail for the *selected*
tangent area on any fixed-dimensional family of literal promoted cells. -/
theorem exists_finset_selectedZeroCellTangentArea_tail_lt
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (k : ℕ) (I : Set ℕ)
    (hdim : ∀ n : I, Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d))
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).toLinearMap.ker = k)
    (hfinite : Measure.euclideanHausdorffMeasure k data.zeroFibre ≠ ∞)
    {δ : ENNReal} (hδ : 0 < δ) :
    ∃ head : Finset I,
      (∑' n : {n : I // n ∉ head},
        selectedZeroCellTangentArea data hclean howner hnonescape hne n) < δ := by
  have hsum : (∑' n : I,
      selectedZeroCellTangentArea data hclean howner hnonescape hne n) ≠ ∞ :=
    ne_top_of_le_ne_top hfinite
      (tsum_selectedZeroCellTangentArea_le_zeroFibre
        data hclean howner hnonescape hne k I hdim)
  have htendsto := ENNReal.tendsto_tsum_compl_atTop_zero hsum
  obtain ⟨head, hhead⟩ := (tendsto_order.1 htendsto).2 δ hδ |>.exists
  exact ⟨head, hhead⟩

end
end VPSP.N2SelectedZeroCellCountableAreaBudget20260926

#print axioms VPSP.N2SelectedZeroCellCountableAreaBudget20260926.tsum_selected_zero_cell_hausdorff_le_zeroFibre
#print axioms VPSP.N2SelectedZeroCellCountableAreaBudget20260926.tsum_selectedZeroCellTangentArea_le_zeroFibre
#print axioms VPSP.N2SelectedZeroCellCountableAreaBudget20260926.exists_finset_selectedZeroCellTangentArea_tail_lt
