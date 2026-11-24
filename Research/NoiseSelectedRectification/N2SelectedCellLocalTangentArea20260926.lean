import Research.NoiseSelectedRectification.N2SelectedCellZeroNormalTrace20260926
import Research.NoiseSelectedRectification.N2SelectedCellIntrinsicInverseGram20260926
import Research.NoiseSelectedRectification.P2ActualTangentSliceArea

/-! Local area transport for the selected inverse's genuine zero-normal
tangent section. The statement remains local to the owned area radius. -/

namespace VPSP.N2SelectedCellLocalTangentArea20260926

open Set MeasureTheory Metric
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2ActualTangentSliceArea
open VPSP.P2ActualInverseTangentJacobian
open VPSP.P2NSRSFixedLevelSlice
open VPSP.N2SelectedCellIntrinsicInverseGram20260926
open VPSP.N2WithinCellAffineGap20260926
open VPSP.N2SelectedCellPhysicalInverseCOV20260926
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N2SelectedCellProjectedGaussian20260926
open VPSP.N2SelectedCellZeroNormalTrace20260926
open VPSP.N2NearLevelCanonicalSubcellCOVAssembly20260926
open VPSP.P2NSRSNearLevelPhysicalAllocation

noncomputable section

/-- The selected inverse in Euclidean product coordinates, restricted to the
frozen zero-normal level, is exactly the already-defined IFT tangent slice. -/
theorem selectedCellEuclideanInverse_zeroNormal_eq_inverseTangentSlice
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (t : (fderiv ℝ (derivativeRangeResidual data.forward
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d))
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).toLinearMap.ker) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    selectedCellEuclideanInverse data hclean howner hnonescape hne n
      (WithLp.toLp 2 (p0.fst, t)) = inverseTangentSlice data hclean x t := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let q := WithLp.toLp 2 (p0.fst, t)
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  have hselected : selectedCellEuclideanInverse data hclean howner hnonescape hne n q =
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).symm q := by
    change selectedCellPhysicalInverse data hclean howner hnonescape hne n (e.symm q) = _
    rw [selectedCellPhysicalInverse_eq_euclideanChart_symm]
    have he : WithLp.toLp 2
        ((nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n).symm
          (e.symm q)) = q := by
      change e (e.symm q) = q
      exact e.apply_symm_apply q
    rw [he]
  change selectedCellEuclideanInverse data hclean howner hnonescape hne n q =
    inverseTangentSlice data hclean x t
  rw [hselected, euclideanRankSelectedProductChart_symm_apply]
  have hp : p0.fst =
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x x).fst := by
    rfl
  change (rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x).symm (p0.fst, t) = _
  rw [hp]
  rfl

/-- On one F-derived positive tangent radius, every measurable subcell of
the selected zero-normal inverse has the literal Hausdorff area formula.
The radius is local; no whole-promoted-image containment is inferred. -/
theorem exists_selectedCellEuclideanInverse_zeroNormal_local_area_formula
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let k := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    ∃ r > 0, ∀ cell ⊆ closedBall p0.snd r, MeasurableSet cell →
      Measure.euclideanHausdorffMeasure k
        ((fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne n
          (WithLp.toLp 2 (p0.fst, t))) '' cell) =
        ∫⁻ t in cell, ENNReal.ofReal
          (normalGramFactor (actualTangentMap data hclean x (p0.fst, t)))
          ∂(Measure.euclideanHausdorffMeasure k) := by
  let α := nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n
  let x : data.stratum α := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) (x : NSRSAmbient d)
  obtain ⟨rD, hrD, hD⟩ := exists_owned_ball_actualZeroSlice_derivative
    data hclean (x : NSRSAmbient d) howner α x.property
  obtain ⟨rA, hrA, _, hArea⟩ := exists_owned_actualZeroSlice_area_formula
    data hclean (x : NSRSAmbient d) howner α x.property
  let r := min rD rA / 2
  have hr : 0 < r := half_pos (lt_min hrD hrA)
  refine ⟨r, hr, ?_⟩
  intro cell hcell hmeas
  have hsubD : cell ⊆ ball p0.snd rD :=
    hcell.trans (closedBall_subset_ball
      ((half_lt_self (lt_min hrD hrA)).trans_le (min_le_left _ _)))
  have hsubA : cell ⊆ closedBall p0.snd rA :=
    hcell.trans (closedBall_subset_closedBall
      ((half_le_self (lt_min hrD hrA).le).trans (min_le_right _ _)))
  have heq : ∀ t ∈ cell,
      selectedCellEuclideanInverse data hclean howner hnonescape hne n
        (WithLp.toLp 2 (p0.fst, t)) =
      actualZeroSlice data hclean (x : NSRSAmbient d) t := by
    intro t ht
    rw [selectedCellEuclideanInverse_zeroNormal_eq_inverseTangentSlice]
    exact (hD t (hsubD ht)).1.symm
  rw [Set.image_congr heq]
  exact (hArea cell hsubA hmeas).2

/-- The measurable zero-normal tangent section of the *actual* selected
image inherits the local area formula, and its selected inverse image lies
in the literal physical promoted cell and zero fibre. -/
theorem exists_actualSelectedZeroSection_local_area_and_physical_subset
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    let k := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    ∃ r > 0,
      let T := {t | WithLp.toLp 2 (p0.fst, t) ∈
        e '' selectedCellChartImage data hclean howner hnonescape hne n} ∩
        closedBall p0.snd r
      MeasurableSet T ∧
      Measure.euclideanHausdorffMeasure k
        ((fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne n
          (WithLp.toLp 2 (p0.fst, t))) '' T) =
        ∫⁻ t in T, ENNReal.ofReal
          (normalGramFactor (actualTangentMap data hclean x (p0.fst, t)))
          ∂(Measure.euclideanHausdorffMeasure k) ∧
      ((fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne n
          (WithLp.toLp 2 (p0.fst, t))) '' T) ⊆
        nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩ data.zeroFibre := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let S := selectedCellChartImage data hclean howner hnonescape hne n
  obtain ⟨r, hr, hArea⟩ :=
    exists_selectedCellEuclideanInverse_zeroNormal_local_area_formula
      data hclean howner hnonescape hne n
  refine ⟨r, hr, ?_⟩
  let T : Set (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker :=
    {t | WithLp.toLp 2 (p0.fst, t) ∈ e '' S} ∩ closedBall p0.snd r
  have hS : MeasurableSet S :=
    measurableSet_nearLevelCanonicalAllocatedCell_chart_image
      data hclean howner hnonescape hne n
  have himage : MeasurableSet (e '' S) :=
    e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hS
  have hinsertion : Continuous (fun t :
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker =>
        WithLp.toLp 2 (p0.fst, t)) := by fun_prop
  have hT : MeasurableSet T :=
    (himage.preimage hinsertion.measurable).inter measurableSet_closedBall
  have hTsub : T ⊆ closedBall p0.snd r := fun _ ht => ht.2
  refine ⟨hT, hArea T hTsub hT, ?_⟩
  rintro z ⟨t, ht, rfl⟩
  rcases ht.1 with ⟨w, hwS, hq⟩
  have hselected : selectedCellEuclideanInverse data hclean howner hnonescape hne n
      (WithLp.toLp 2 (p0.fst, t)) =
      selectedCellPhysicalInverse data hclean howner hnonescape hne n w := by
    rw [← hq]
    change selectedCellPhysicalInverse data hclean howner hnonescape hne n
      (e.symm (e w)) = _
    rw [e.symm_apply_apply]
  change selectedCellEuclideanInverse data hclean howner hnonescape hne n
    (WithLp.toLp 2 (p0.fst, t)) ∈
      nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩ data.zeroFibre
  rw [hselected]
  have hcell : selectedCellPhysicalInverse data hclean howner hnonescape hne n w ∈
      nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n := by
    rw [← selectedCellPhysicalInverse_image_eq_cell data hclean howner hnonescape hne n]
    exact ⟨w, hwS, rfl⟩
  have hbase : data.forward x = data.target :=
    forward_eq_target_of_mem_stratum data
      (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n)
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n).property
  have hp0 : p0.fst = derivativeRangeProjection (fderiv ℝ data.forward x) data.target := by
    change derivativeRangeProjection (fderiv ℝ data.forward x) (data.forward x) = _
    rw [hbase]
  have hcoord : (e w).fst = derivativeRangeProjection
      (fderiv ℝ data.forward x) data.target := by
    calc
      (e w).fst = p0.fst := by simpa only [WithLp.toLp_fst] using congrArg (fun q => q.fst) hq
      _ = _ := hp0
  have hzero := (selectedCell_forward_eq_target_iff_zeroNormalCoordinate
    data hclean howner hnonescape hne n w hwS).mpr hcoord
  exact ⟨hcell, sub_eq_zero.mpr hzero⟩

end
end VPSP.N2SelectedCellLocalTangentArea20260926

#print axioms VPSP.N2SelectedCellLocalTangentArea20260926.selectedCellEuclideanInverse_zeroNormal_eq_inverseTangentSlice
#print axioms VPSP.N2SelectedCellLocalTangentArea20260926.exists_selectedCellEuclideanInverse_zeroNormal_local_area_formula
#print axioms VPSP.N2SelectedCellLocalTangentArea20260926.exists_actualSelectedZeroSection_local_area_and_physical_subset
