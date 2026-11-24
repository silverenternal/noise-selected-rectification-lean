import Research.NoiseSelectedRectification.P2ActualWeightedSliceArea

/-!
# N1 fixed-slice weighted `dH / J` formula

This local middleware specializes the verified fixed-slice weighted area
transport to the literal physical density `w / normalGram`.  It is an
integral-level COV formula on one compact Borel slice cell.  It does not state
a tube volume formula, a coarea formula, or a countable assembly.
-/

namespace VPSP.P2N1FixedSliceWeightedAreaCOV20260924

open MeasureTheory Set Metric
open scoped ENNReal
open VPSP.P1RectangularNormalGram VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2ActualTangentSliceArea VPSP.P2ActualWeightedSliceArea
open VPSP.P2ActualInverseTangentJacobian VPSP.P2NSRSPivotNormalScale

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)

/-- On every Borel subcell of one compact, locally owned tangent ball, the
physical `dH / normalGram` integral equals its exact fixed-slice pullback.
The source Jacobian is the actual metric Jacobian of the slice, represented
by `normalGramFactor actualTangentMap`; the denominator is the live physical
normal Gram evaluated at the slice image. -/
theorem exists_owned_actualZeroSlice_dH_div_normalGram_integral
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (hx : x ∈ data.stratum alpha) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    let sliceJ := fun t => ENNReal.ofReal
      (normalGramFactor (actualTangentMap data hclean x (p0.fst, t)))
    ∃ r > 0, ∀ cell ⊆ closedBall p0.snd r, MeasurableSet cell →
      ∀ w : NSRSAmbient d → ℝ, Measurable w →
        (∫⁻ z in actualZeroSlice data hclean x '' cell,
          ENNReal.ofReal (w z / data.normalGram z)
          ∂(Measure.euclideanHausdorffMeasure n)) =
        ∫⁻ t in cell, sliceJ t *
          ENNReal.ofReal (w (actualZeroSlice data hclean x t) /
            data.normalGram (actualZeroSlice data hclean x t))
          ∂(Measure.euclideanHausdorffMeasure n) := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  obtain ⟨r, hr, harea⟩ := exists_owned_actualZeroSlice_weighted_area
    data hclean x howner alpha hx
  refine ⟨r, hr, ?_⟩
  intro cell hcell hcellmeas w hw
  have hgram : Measurable data.normalGram := by
    unfold NSRSFibreSkeleton.normalGram
    exact measurable_normalGramFactor_rankSelectedNormalRestriction data.forward hclean.1
  have hweight : Measurable (fun z : NSRSAmbient d =>
      ENNReal.ofReal (w z / data.normalGram z)) :=
    (hw.div hgram).ennreal_ofReal
  simpa only using (harea cell hcell hcellmeas).2.2
    (fun z => ENNReal.ofReal (w z / data.normalGram z)) hweight

end
end VPSP.P2N1FixedSliceWeightedAreaCOV20260924

#print axioms VPSP.P2N1FixedSliceWeightedAreaCOV20260924.exists_owned_actualZeroSlice_dH_div_normalGram_integral
