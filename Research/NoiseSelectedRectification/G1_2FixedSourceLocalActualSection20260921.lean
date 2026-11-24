import Research.NoiseSelectedRectification.P2NSRSFixedSourceTangentBallBorelArea

namespace VPSP.G1_2FixedSourceLocalActualSection20260921

open Metric Set Topology MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSFixedSourceTangentBallBorelArea
open VPSP.P2ActualTangentSliceArea VPSP.P2ActualInverseTangentJacobian

noncomputable section

/-- A Borel ambient set with a *separately certified* fixed-source local
actual-slice image admits a measurable tangent section whose graph is exactly
that set.  The source-ball image certificate is retained explicitly: this
local chart construction does not obtain it from an allocated rectangle. -/
theorem exists_owned_local_actualZeroSlice_section_graph_area
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧
      let C := closedBall p0 r
      IsCompact C ∧ MeasurableSet C ∧
      C ⊆ (euclideanRankSelectedProductChart data.forward hf x).target ∧
      ∀ B : Set (NSRSAmbient d), MeasurableSet B →
        B ⊆ actualZeroSlice data hclean x '' closedBall p0.snd (min (r / 2) s) →
        ∃ cell : Set ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker),
          MeasurableSet cell ∧
          cell ⊆ closedBall p0.snd (min (r / 2) s) ∧
          (∀ t ∈ cell, WithLp.toLp 2 (p0.fst, t) ∈ C) ∧
          (∀ y ∈ B, ∃ t ∈ cell, actualZeroSlice data hclean x t = y) ∧
          (∀ t ∈ cell, actualZeroSlice data hclean x t ∈ B) ∧
          ContinuousOn (actualZeroSlice data hclean x) cell ∧
          Measure.euclideanHausdorffMeasure n (actualZeroSlice data hclean x '' cell) =
            ∫⁻ t in cell, ENNReal.ofReal
              (normalGramFactor (actualTangentMap data hclean x (p0.fst, t))) ∂
                (Measure.euclideanHausdorffMeasure n) := by
  dsimp only
  obtain ⟨r, s, hr, hs, hcompact, hC, htarget, _hderiv, hcontinuous, hlocal⟩ :=
    exists_owned_common_window_tangentBall_borel_pullback_area data hclean howner alpha hx
  refine ⟨r, s, hr, hs, hcompact, hC, htarget, ?_⟩
  intro B hB hBsub
  dsimp only at hlocal
  obtain ⟨hcell, himage, _howned, harea⟩ := hlocal B hB hBsub
  let cell := closedBall
    (euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x).snd (min (r / 2) s) ∩
    ((fun t => WithLp.toLp 2
      ((euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).fst, t)) ⁻¹' closedBall
          (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) x x) r ∩
      (actualZeroSlice data hclean x) ⁻¹' B)
  refine ⟨cell, hcell, ?_, ?_, ?_, ?_, hcontinuous.mono ?_, harea⟩
  · intro t ht
    exact ht.1
  · intro t ht
    exact ht.2.1
  · intro y hy
    have hy' : y ∈ actualZeroSlice data hclean x '' cell := by
      rw [himage]
      exact hy
    rcases hy' with ⟨t, ht, hty⟩
    exact ⟨t, ht, hty⟩
  · intro t ht
    exact ht.2.2
  · intro t ht
    exact (mem_closedBall.mp ht.1).trans (min_le_right _ _)

end
end VPSP.G1_2FixedSourceLocalActualSection20260921

#print axioms VPSP.G1_2FixedSourceLocalActualSection20260921.exists_owned_local_actualZeroSlice_section_graph_area
