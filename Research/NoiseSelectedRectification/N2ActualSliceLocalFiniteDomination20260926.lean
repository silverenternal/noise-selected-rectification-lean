import Research.NoiseSelectedRectification.P2ActualWeightedSliceArea

/-!
# F-derived local finite physical transport constant

The actual zero-slice area identity has a tangent Jacobian.  Its continuity
on the F-derived closed ball supplies a finite bound on that one ball, and
therefore a local domination of the physical Hausdorff image measure by the
unweighted source pushforward.  The constant depends on the base point and
owner; no countable-family uniform constant is asserted.
-/

namespace VPSP.N2ActualSliceLocalFiniteDomination20260926

open MeasureTheory Set Metric
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2ActualFullRectangleDCT VPSP.P2ActualInverseTangentJacobian
open VPSP.P2ActualTangentSliceArea VPSP.P2ActualWeightedSliceArea

noncomputable section

/-- The actual NSR zero-slice map admits an F-derived local finite constant
for every nonnegative measurable physical observable.  This uses the real
weighted Hausdorff area identity, not ambient square COV. -/
theorem exists_actualZeroSlice_local_finite_image_integral_bound
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    ∃ r > 0, ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ cell ⊆ closedBall p0.snd r, MeasurableSet cell →
        ∀ w : NSRSAmbient d → ℝ≥0∞, Measurable w →
          (∫⁻ z in actualZeroSlice data hclean x '' cell, w z
              ∂Measure.euclideanHausdorffMeasure n) ≤
            C * (∫⁻ t in cell, w (actualZeroSlice data hclean x t)
              ∂Measure.euclideanHausdorffMeasure n) := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let n := Module.finrank ℝ
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
  let j : _ → ℝ := fun t =>
    normalGramFactor (actualTangentMap data hclean x (p0.fst, t))
  obtain ⟨rC, hrC, _, hcont⟩ :=
    exists_actualSlice_continuous_density_ball data hclean x howner alpha hx
  obtain ⟨rA, hrA, harea⟩ :=
    exists_owned_actualZeroSlice_weighted_area data hclean x howner alpha hx
  let r := min rC rA
  have hr : 0 < r := lt_min hrC hrA
  have hsubC : closedBall p0.snd r ⊆ closedBall p0.snd rC :=
    closedBall_subset_closedBall (min_le_left _ _)
  have hsubA : closedBall p0.snd r ⊆ closedBall p0.snd rA :=
    closedBall_subset_closedBall (min_le_right _ _)
  have hcompact : IsCompact (closedBall p0.snd r) := isCompact_closedBall _ _
  obtain ⟨R, hR⟩ := hcompact.bddAbove_image (hcont.mono hsubC)
  let C : ℝ≥0∞ := ENNReal.ofReal R
  have hC : C ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨r, hr, C, hC, ?_⟩
  intro cell hcell hmeas w hw
  obtain ⟨_, _, hweighted⟩ := harea cell (hcell.trans hsubA) hmeas
  have hJ : ∀ t ∈ cell, ENNReal.ofReal (j t) ≤ C := by
    intro t ht
    exact ENNReal.ofReal_le_ofReal (hR ⟨t, hcell ht, rfl⟩)
  rw [hweighted w hw]
  calc
    (∫⁻ t in cell, ENNReal.ofReal (j t) * w (actualZeroSlice data hclean x t)
      ∂Measure.euclideanHausdorffMeasure n) ≤
      ∫⁻ t in cell, C * w (actualZeroSlice data hclean x t)
        ∂Measure.euclideanHausdorffMeasure n := by
      apply setLIntegral_mono' hmeas
      intro t ht
      simpa only [mul_comm] using
        mul_le_mul_right (hJ t ht) (w (actualZeroSlice data hclean x t))
    _ = C * (∫⁻ t in cell, w (actualZeroSlice data hclean x t)
      ∂Measure.euclideanHausdorffMeasure n) := by
      rw [lintegral_const_mul' _ _ hC]

end
end VPSP.N2ActualSliceLocalFiniteDomination20260926

#print axioms VPSP.N2ActualSliceLocalFiniteDomination20260926.exists_actualZeroSlice_local_finite_image_integral_bound
