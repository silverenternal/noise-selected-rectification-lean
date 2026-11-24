import Research.NoiseSelectedRectification.P2NSRSFixedSourceWindowImageSubset
import Research.NoiseSelectedRectification.P2NSRSActualZeroSlicePhysicalBaseArea

/-!
# Fixed-source zero-fibre Borel section and area atom

This packages the strongest currently derivable local source statement.  A
Borel zero-fibre set which is already certified to lie in one derived common
window has a measurable tangent pullback and exact re-image.  If it is also
presented as the image of a measurable tangent cell in the checked area ball,
its owned physical base and Hausdorff area are identified.  The two geometric
containment certificates remain explicit hypotheses.
-/

namespace VPSP.G1_2FixedSourceZeroFibreAreaAtom20260919

open Set Metric MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSFixedSourceWindowImageSubset
open VPSP.P2NSRSPhysicalBaseIncidence VPSP.P2ActualTangentSliceArea VPSP.P2ActualInverseTangentJacobian
open VPSP.P2NSRSActualZeroSlicePhysicalBaseArea

noncomputable section

/-- Local source-to-owned-base realization with a separate area certificate.
The common-window image containment is the exact missing source geometry; it
is not inferred from allocation. -/
theorem exists_fixed_source_zero_fibre_pullback_and_owned_area
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (B : Set (NSRSAmbient d)) (hB : MeasurableSet B)
    (hBzero : B ⊆ data.zeroFibre)
    (cell : Set ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (hcell : MeasurableSet cell)
    (hcell_ball : ∀ r : ℝ, 0 < r → cell ⊆ closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd r)
    (hBimage : B = actualZeroSlice data hclean x '' cell)
    (rC : ℝ) (hrC : 0 < rC)
    (hC : MeasurableSet (closedBall (euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x) rC))
    (htarget : closedBall (euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x) rC ⊆
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).target)
    (hactual : ∀ t,
      WithLp.toLp 2 ((euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).fst, t) ∈
        closedBall (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x) rC →
      actualZeroSlice data hclean x t =
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm
          (WithLp.toLp 2 ((euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) x x).fst, t)))
    (hBwindow : B ⊆ actualZeroSlice data hclean x ''
      ((fun t => WithLp.toLp 2
        ((euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).fst, t)) ⁻¹'
        closedBall (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x) rC)) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    MeasurableSet ((fun t => WithLp.toLp 2 (p0.fst, t)) ⁻¹' closedBall p0 rC ∩
      (actualZeroSlice data hclean x) ⁻¹' B) ∧
    actualZeroSlice data hclean x ''
      ((fun t => WithLp.toLp 2 (p0.fst, t)) ⁻¹' closedBall p0 rC ∩
        (actualZeroSlice data hclean x) ⁻¹' B) = B ∧
    canonicalOwnedPhysicalBase data B = B ∧
    Measure.euclideanHausdorffMeasure
        (Module.finrank ℝ
          (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) B =
      ∫⁻ t in cell, ENNReal.ofReal
        (normalGramFactor (actualTangentMap data hclean x (p0.fst, t)))
        ∂(Measure.euclideanHausdorffMeasure
          (Module.finrank ℝ
            (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
  obtain ⟨rA, hrA, harea⟩ :=
    exists_owned_actualZeroSlice_physicalBase_area_formula data hclean x howner alpha hx
  have hlocal : ContinuousOn
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).symm
      (closedBall p0 rC) :=
    (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).continuousOn_symm.mono htarget
  have hcoord : Continuous (fun t => WithLp.toLp 2 (p0.fst, t)) :=
    (WithLp.homeomorphProd 2
      (fderiv ℝ data.forward x).toLinearMap.range
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker).symm.continuous.comp
      (continuous_const.prodMk continuous_id)
  have hBsub : B ⊆ actualZeroSlice data hclean x ''
      ((fun t => WithLp.toLp 2 (p0.fst, t)) ⁻¹' closedBall p0 rC) := by
    simpa [p0] using hBwindow
  classical
  obtain ⟨hpull_meas, hpull_image⟩ :=
    borel_subset_actualImage_pullback
      (C := closedBall p0 rC) hC
      (coordinate := fun t => WithLp.toLp 2 (p0.fst, t)) hcoord
      (localInverse := (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).symm)
      (fallback := fun _ => x) hlocal continuous_const.continuousOn
      (actual := actualZeroSlice data hclean x)
      (hactual := hactual)
      B hB hBsub
  have hbase : canonicalOwnedPhysicalBase data B = B := by
    rw [canonicalOwnedPhysicalBase, inter_eq_left.mpr]
    intro z hz
    exact sub_eq_zero.mp (hBzero hz)
  have hcellA : cell ⊆ closedBall p0.snd rA := by
    exact hcell_ball rA hrA
  have hareaB := harea cell hcellA hcell
  refine ⟨hpull_meas, hpull_image, hbase, ?_⟩
  rw [hBimage]
  rw [← hareaB.1]
  exact hareaB.2

end
end VPSP.G1_2FixedSourceZeroFibreAreaAtom20260919

#print axioms VPSP.G1_2FixedSourceZeroFibreAreaAtom20260919.exists_fixed_source_zero_fibre_pullback_and_owned_area
