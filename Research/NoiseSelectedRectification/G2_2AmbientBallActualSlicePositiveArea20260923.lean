import Research.NoiseSelectedRectification.G2_2ActualSliceTangentBallOccupancy20260923
import Research.NoiseSelectedRectification.G2_2FixedRankLocalizedPositiveArea20260923

/-!
# Positive area in a literal ambient zero-fibre ball

This is the local composition of two independent facts: an owned inverse
chart supplies a tangent ball whose actual zero slice stays in a prescribed
ambient zero-fibre ball, and a positive normal-Gram density with an exact area
formula gives that slice image positive intrinsic Hausdorff measure.  The
normal-Gram floor and area identity remain explicit hypotheses; neither is a
consequence of the occupancy assertion.
-/

namespace VPSP.G2_2AmbientBallActualSlicePositiveArea20260923

open Filter Metric Set Topology MeasureTheory
open scoped ENNReal
open VPSP.P1RectangularNormalGram
open VPSP.P1ProjectedDerivativeRankChart VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2ActualTangentSliceArea
open VPSP.P2ActualInverseTangentJacobian

noncomputable section

/-- A tangent ball which is known to lie in a literal ambient zero-fibre ball
has a positive-area actual-slice image when its live normal-Gram density has a
positive measurable floor and the displayed local area formula holds. -/
theorem positive_actualSlice_tangentBall_area_inside_ambientBall_zeroFibre
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) (ε ρ : ℝ) (c : ℝ≥0∞)
    (hρ : 0 < ρ) (hc : 0 < c)
    (hinside : Metric.ball
        (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).snd ρ ⊆
      (actualZeroSlice data hclean x) ⁻¹'
        (Metric.ball x ε ∩ data.zeroFibre))
    (hmeas : Measurable (fun t => ENNReal.ofReal
      (normalGramFactor (actualTangentMap data hclean x
        ((euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).fst, t)))))
    (hfloor : ∀ t ∈ Metric.ball
        (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).snd ρ,
      c ≤ ENNReal.ofReal (normalGramFactor (actualTangentMap data hclean x
        ((euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).fst, t))))
    (harea : Measure.euclideanHausdorffMeasure
      (Module.finrank ℝ (fderiv ℝ
        (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
      (actualZeroSlice data hclean x '' Metric.ball
        (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).snd ρ) =
        ∫⁻ t in Metric.ball
          (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) x x).snd ρ,
          ENNReal.ofReal (normalGramFactor (actualTangentMap data hclean x
            ((euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) x x).fst, t))) ∂
            Measure.euclideanHausdorffMeasure
              (Module.finrank ℝ (fderiv ℝ
                (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) :
    0 < Measure.euclideanHausdorffMeasure
      (Module.finrank ℝ (fderiv ℝ
        (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
      (actualZeroSlice data hclean x '' Metric.ball
        (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).snd ρ) ∧
    actualZeroSlice data hclean x '' Metric.ball
        (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).snd ρ ⊆
      Metric.ball x ε ∩ data.zeroFibre := by
  constructor
  · exact VPSP.G2_2FixedRankLocalizedPositiveArea20260923.positive_actualZeroSlice_area_of_tangentBall_density_floor
        data hclean x _ _ ρ c (by rfl) hρ hc hmeas hfloor harea
  · exact Set.image_subset_iff.mpr hinside

/-- For an owned clean-stratum anchor, local chart occupancy can be composed
with any radius-uniform normal-Gram floor and exact tangent-ball area formula.
The conclusion is only for one literal ambient ball and its actual-slice
subimage. -/
theorem exists_positive_actualSlice_tangentBall_area_inside_ambientBall_zeroFibre
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (ε : ℝ) (hε : 0 < ε) (c : ℝ≥0∞) (hc : 0 < c)
    (hmeas : Measurable (fun t => ENNReal.ofReal
      (normalGramFactor (actualTangentMap data hclean x
        ((euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).fst, t)))))
    (hfloor : ∀ ρ : ℝ, 0 < ρ → ∀ t ∈ Metric.ball
        (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).snd ρ,
      c ≤ ENNReal.ofReal (normalGramFactor (actualTangentMap data hclean x
        ((euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).fst, t))))
    (harea : ∀ ρ : ℝ, 0 < ρ → Measure.euclideanHausdorffMeasure
      (Module.finrank ℝ (fderiv ℝ
        (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
      (actualZeroSlice data hclean x '' Metric.ball
        (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).snd ρ) =
        ∫⁻ t in Metric.ball
          (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) x x).snd ρ,
          ENNReal.ofReal (normalGramFactor (actualTangentMap data hclean x
            ((euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) x x).fst, t))) ∂
            Measure.euclideanHausdorffMeasure
              (Module.finrank ℝ (fderiv ℝ
                (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) :
    ∃ ρ : ℝ, 0 < ρ ∧
      0 < Measure.euclideanHausdorffMeasure
        (Module.finrank ℝ (fderiv ℝ
          (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
        (actualZeroSlice data hclean x '' Metric.ball
          (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) x x).snd ρ) ∧
      actualZeroSlice data hclean x '' Metric.ball
          (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) x x).snd ρ ⊆
        Metric.ball x ε ∩ data.zeroFibre := by
  obtain ⟨ρ, hρ, hinside⟩ :=
    VPSP.G2_2ActualSliceTangentBallOccupancy20260923.exists_actualSlice_tangentBall_inside_ambientBall_zeroFibre
        data hclean howner alpha hx ε hε
  refine ⟨ρ, hρ, ?_⟩
  exact positive_actualSlice_tangentBall_area_inside_ambientBall_zeroFibre
    data hclean x ε ρ c hρ hc hinside hmeas (hfloor ρ hρ) (harea ρ hρ)

end
end VPSP.G2_2AmbientBallActualSlicePositiveArea20260923

#print axioms VPSP.G2_2AmbientBallActualSlicePositiveArea20260923.positive_actualSlice_tangentBall_area_inside_ambientBall_zeroFibre
#print axioms VPSP.G2_2AmbientBallActualSlicePositiveArea20260923.exists_positive_actualSlice_tangentBall_area_inside_ambientBall_zeroFibre
