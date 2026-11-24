import Research.NoiseSelectedRectification.P2ActualBochnerSliceArea

/-!
# Literal-fibre Hausdorff bridge for an actual NSR-S zero slice

The fixed-chart nonlinear area theorem supplies a Hausdorff formula on a
local tangent cell.  This module makes its physical meaning explicit: the
same actual Euclidean zero slice lies in the literal equation
`forward z = target`.  It remains a fixed-normal-coordinate statement; it
does not identify a nonlinear tube's ambient volume with a normal--tangent
product measure.
-/

namespace VPSP.P2ActualZeroSliceLiteralHausdorff

open MeasureTheory Set Metric
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2ActualTangentSliceArea VPSP.P2ActualInverseTangentJacobian
open VPSP.P2ActualBochnerSliceArea

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- On one positive actual zero-slice ball, every point solves the literal
target equation and every measurable tangent subcell has its exact ambient
Hausdorff area.  The density is the rectangular Jacobian of the actual slice,
not a claimed ambient coarea density. -/
theorem exists_owned_actualZeroSlice_literal_fibre_hausdorff
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) (x : NSRSAmbient d)
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward (x : NSRSAmbient d))
        (x : NSRSAmbient d)).toLinearMap.ker
    ∃ r > 0,
      (∀ t ∈ closedBall p0.snd r,
        data.forward (actualZeroSlice data hclean (x : NSRSAmbient d) t) = data.target) ∧
      ∀ cell ⊆ closedBall p0.snd r, MeasurableSet cell →
        Measure.euclideanHausdorffMeasure n
          (actualZeroSlice data hclean (x : NSRSAmbient d) '' cell) =
          ∫⁻ t in cell, ENNReal.ofReal
            (normalGramFactor (actualTangentMap data hclean (x : NSRSAmbient d)
              (p0.fst, t)))
            ∂(Measure.euclideanHausdorffMeasure n) := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) (x : NSRSAmbient d)
  let n := Module.finrank ℝ
    (fderiv ℝ (derivativeRangeResidual data.forward (x : NSRSAmbient d))
      (x : NSRSAmbient d)).toLinearMap.ker
  obtain ⟨r, hr, _hderiv, harea⟩ :=
    exists_owned_actualZeroSlice_area_formula data hclean (x : NSRSAmbient d)
      howner alpha x.property
  refine ⟨r, hr, ?_, ?_⟩
  · intro t ht
    exact forward_eq_target_of_mem_stratum data alpha
      ((harea (closedBall p0.snd r) (subset_rfl) isClosed_closedBall.measurableSet).1 t ht)
  · intro cell hcell hmeas
    exact (harea cell hcell hmeas).2

/-- A closed local tangent subcell has a compact, hence Borel, actual image.
The image is contained in the literal zero fibre and carries the exact
ambient Hausdorff area supplied by the nonlinear chart.  This packages the
measurable physical-domain fact needed to use that area identity as an
ordinary ambient integral. -/
theorem exists_owned_actualZeroSlice_closedCell_literal_fibre_borel_hausdorff
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) (x : NSRSAmbient d)
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward (x : NSRSAmbient d))
        (x : NSRSAmbient d)).toLinearMap.ker
    ∃ r > 0, ∀ cell ⊆ closedBall p0.snd r, IsClosed cell →
      IsCompact (actualZeroSlice data hclean (x : NSRSAmbient d) '' cell) ∧
      MeasurableSet (actualZeroSlice data hclean (x : NSRSAmbient d) '' cell) ∧
      actualZeroSlice data hclean (x : NSRSAmbient d) '' cell ⊆
        {z | data.forward z = data.target} ∧
      Measure.euclideanHausdorffMeasure n
          (actualZeroSlice data hclean (x : NSRSAmbient d) '' cell) =
        ∫⁻ t in cell, ENNReal.ofReal
          (normalGramFactor (actualTangentMap data hclean (x : NSRSAmbient d)
            (p0.fst, t)))
          ∂(Measure.euclideanHausdorffMeasure n) := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) (x : NSRSAmbient d)
  let n := Module.finrank ℝ
    (fderiv ℝ (derivativeRangeResidual data.forward (x : NSRSAmbient d))
      (x : NSRSAmbient d)).toLinearMap.ker
  obtain ⟨rL, hrL, hL⟩ :=
    exists_owned_actualZeroSlice_literal_fibre_hausdorff data hclean howner alpha x
  obtain ⟨rC, hrC, hcont, _⟩ :=
    exists_actualSlice_continuous_density_closedBall data hclean
      (x : NSRSAmbient d) howner alpha x.property
  have hsubL : closedBall p0.snd (min rL rC) ⊆ closedBall p0.snd rL :=
    closedBall_subset_closedBall (min_le_left _ _)
  have hsubC : closedBall p0.snd (min rL rC) ⊆ closedBall p0.snd rC :=
    closedBall_subset_closedBall (min_le_right _ _)
  refine ⟨min rL rC, lt_min hrL hrC, ?_⟩
  intro cell hcell hclosed
  have hcompact : IsCompact cell :=
    (isCompact_closedBall p0.snd (min rL rC)).of_isClosed_subset hclosed hcell
  have himage : IsCompact (actualZeroSlice data hclean (x : NSRSAmbient d) '' cell) :=
    hcompact.image_of_continuousOn ((hcont.mono hsubC).mono hcell)
  refine ⟨himage, himage.measurableSet, ?_, ?_⟩
  · rintro z ⟨t, ht, rfl⟩
    exact hL.1 t (hsubL (hcell ht))
  · exact hL.2 cell (hcell.trans hsubL) hclosed.measurableSet

#print axioms exists_owned_actualZeroSlice_literal_fibre_hausdorff
#print axioms exists_owned_actualZeroSlice_closedCell_literal_fibre_borel_hausdorff

end
end VPSP.P2ActualZeroSliceLiteralHausdorff
