import Research.NoiseSelectedRectification.G2_2FixedRankLocalizedCanonicalSliceAreaCertificate20260923

/-!
# Positive area from an actual tangent-ball subcell

A localized zero slice has positive intrinsic Hausdorff mass only when its
actual tangent-domain realization contains a positive-radius tangent ball and
the normal-Gram density has a positive measurable lower bound there.  Mere
nonemptiness of the slice is insufficient in positive dimension.
-/

namespace VPSP.G2_2FixedRankLocalizedPositiveArea20260923

open Filter Metric Set Topology MeasureTheory
open scoped ENNReal
open VPSP.P1RectangularNormalGram

noncomputable section

/-- A measurable tangent subcell which contains a genuine tangent ball has
positive intrinsic Hausdorff measure, provided the displayed normal-Gram
area density has a positive measurable floor on that cell.  The conclusion is
about the image only through the supplied exact area identity; it does not
infer a tangent ball from openness of an ambient allocated cell. -/
theorem positive_hausdorffMeasure_image_of_tangentBall_density_floor
    {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : E → X) (tangentCell : Set E) (g : E → ℝ≥0∞)
    (n : ℕ) (t0 : E) (ρ : ℝ) (c : ℝ≥0∞)
    (hball : Metric.ball t0 ρ ⊆ tangentCell)
    (hρ : 0 < ρ) (hc : 0 < c)
    (hg : Measurable g)
    (hfloor : ∀ t ∈ tangentCell, c ≤ g t)
    (hn : n = Module.finrank ℝ E)
    (harea : Measure.euclideanHausdorffMeasure n (f '' tangentCell) =
      ∫⁻ t in tangentCell, g t ∂Measure.euclideanHausdorffMeasure n) :
    0 < Measure.euclideanHausdorffMeasure n (f '' tangentCell) := by
  subst n
  let μ : Measure E := Measure.euclideanHausdorffMeasure (Module.finrank ℝ E)
  have hballpos : 0 < μ (Metric.ball t0 ρ) := by
    rw [show μ = volume from InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    exact Metric.measure_ball_pos volume t0 hρ
  have hcellpos : 0 < μ tangentCell := lt_of_lt_of_le hballpos (measure_mono hball)
  have hconst : Measurable (fun _ : E => c) := measurable_const
  have hmono : (∫⁻ _ in tangentCell, c ∂μ) ≤ ∫⁻ t in tangentCell, g t ∂μ :=
    MeasureTheory.setLIntegral_mono hg hfloor
  rw [MeasureTheory.setLIntegral_const] at hmono
  rw [harea]
  exact lt_of_lt_of_le (ENNReal.mul_pos hc.ne' hcellpos.ne') hmono

/-- The previous criterion applied to an actual zero-slice tangent realization.
The equality may come from the local ambient-ball area certificate.  The
hypotheses make explicit the two missing local facts: positive-radius tangent
occupancy and a measurable positive density floor. -/
theorem positive_actualZeroSlice_area_of_tangentBall_density_floor
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : VPSP.P2NSRSFibreSkeleton.NSRSFibreSkeleton d m ι)
    (hclean : VPSP.P2NSRSCleanStratumCompatibility.HasCleanStratumCompatibility data)
    (x : VPSP.P2NSRSFibreSkeleton.NSRSAmbient d)
    (tangentCell : Set
      ((fderiv ℝ (VPSP.P1ProjectedDerivativeRankChart.derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (t0 : (fderiv ℝ (VPSP.P1ProjectedDerivativeRankChart.derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (ρ : ℝ) (c : ℝ≥0∞)
    (hball : Metric.ball t0 ρ ⊆ tangentCell)
    (hρ : 0 < ρ) (hc : 0 < c)
    (hmeas : Measurable (fun t => ENNReal.ofReal
      (normalGramFactor (VPSP.P2ActualInverseTangentJacobian.actualTangentMap data hclean x
        ((VPSP.P2NSRSEuclideanProductCoordinate.euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).fst, t)))))
    (hfloor : ∀ t ∈ tangentCell, c ≤ ENNReal.ofReal
      (normalGramFactor (VPSP.P2ActualInverseTangentJacobian.actualTangentMap data hclean x
        ((VPSP.P2NSRSEuclideanProductCoordinate.euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).fst, t))))
    (harea : Measure.euclideanHausdorffMeasure
      (Module.finrank ℝ (fderiv ℝ
        (VPSP.P1ProjectedDerivativeRankChart.derivativeRangeResidual data.forward x) x).toLinearMap.ker)
      (VPSP.P2ActualTangentSliceArea.actualZeroSlice data hclean x '' tangentCell) =
        ∫⁻ t in tangentCell, ENNReal.ofReal
          (normalGramFactor (VPSP.P2ActualInverseTangentJacobian.actualTangentMap data hclean x
            ((VPSP.P2NSRSEuclideanProductCoordinate.euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) x x).fst, t))) ∂
            (Measure.euclideanHausdorffMeasure
              (Module.finrank ℝ (fderiv ℝ
                (VPSP.P1ProjectedDerivativeRankChart.derivativeRangeResidual data.forward x) x).toLinearMap.ker))) :
    0 < Measure.euclideanHausdorffMeasure
      (Module.finrank ℝ (fderiv ℝ
        (VPSP.P1ProjectedDerivativeRankChart.derivativeRangeResidual data.forward x) x).toLinearMap.ker)
      (VPSP.P2ActualTangentSliceArea.actualZeroSlice data hclean x '' tangentCell) := by
  exact positive_hausdorffMeasure_image_of_tangentBall_density_floor
    (VPSP.P2ActualTangentSliceArea.actualZeroSlice data hclean x) tangentCell _ _ t0 ρ c
    hball hρ hc hmeas hfloor rfl harea

end
end VPSP.G2_2FixedRankLocalizedPositiveArea20260923

#print axioms VPSP.G2_2FixedRankLocalizedPositiveArea20260923.positive_hausdorffMeasure_image_of_tangentBall_density_floor
#print axioms VPSP.G2_2FixedRankLocalizedPositiveArea20260923.positive_actualZeroSlice_area_of_tangentBall_density_floor
