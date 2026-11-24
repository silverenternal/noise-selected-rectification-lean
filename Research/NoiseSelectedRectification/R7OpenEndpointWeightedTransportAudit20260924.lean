import Research.NoiseSelectedRectification.R7PositiveWindowTransportEndpointAudit20260924
import Research.NoiseSelectedRectification.R7FiniteWeightedTaggedSquareTransport20260923

/-!
# R7 open-endpoint weighted square transport middleware

The `Ioc 0 b` endpoint is not a `withDensity` restriction obstruction.
Both square-branch source measures and their Jacobian-weighted targets agree
literally with their closed-at-zero presentations, because the source already
excludes `x = 0` and every target density is absolutely continuous to volume.

This module lifts any actual open-window *square-coordinate* transport through
measurable weights and retains both sign tags.  It deliberately does not claim
an escape-coordinate transport: the still missing step is the distinct
logarithmic Jacobian equality from `target (Ioc 0 b)` to a density relative to
`Bool × volume`.
-/

namespace VPSP.R7OpenEndpointWeightedTransportAudit20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.R7FinitePositiveBranchMap20260923
open VPSP.R7FiniteNegativeBranchMap20260923
open VPSP.R7FiniteTaggedSquareMap20260923
open VPSP.R7FiniteWeightedSquareTransport20260923
open VPSP.R7FiniteWeightedTaggedSquareTransport20260923
noncomputable section

lemma source_Ioc_zero_eq_source_Icc_zero (b : ℝ) :
    source (Ioc 0 b) = source (Icc 0 b) := by
  unfold source
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_Icc]
  constructor
  · rintro ⟨hx, h0, hb⟩
    exact ⟨hx, le_of_lt h0, hb⟩
  · rintro ⟨hx, _h0, hb⟩
    refine ⟨hx, ?_, hb⟩
    change 0 < x ^ 2
    exact sq_pos_of_pos hx

lemma sourceNeg_Ioc_zero_eq_sourceNeg_Icc_zero (b : ℝ) :
    sourceNeg (Ioc 0 b) = sourceNeg (Icc 0 b) := by
  unfold sourceNeg
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_Icc]
  constructor
  · rintro ⟨hx, h0, hb⟩
    exact ⟨hx, le_of_lt h0, hb⟩
  · rintro ⟨hx, _h0, hb⟩
    refine ⟨hx, ?_, hb⟩
    change 0 < x ^ 2
    exact sq_pos_of_neg hx

lemma target_Ioc_zero_eq_target_Icc_zero (b : ℝ) :
    target (Ioc 0 b) = target (Icc 0 b) := by
  unfold target
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc

lemma weightedSource_Ioc_zero_eq_weightedSource_Icc_zero (b : ℝ) (w : ℝ → ENNReal) :
    weightedSource (Ioc 0 b) w = weightedSource (Icc 0 b) w := by
  unfold weightedSource
  rw [source_Ioc_zero_eq_source_Icc_zero]

lemma weightedSourceNeg_Ioc_zero_eq_weightedSourceNeg_Icc_zero (b : ℝ) (w : ℝ → ENNReal) :
    weightedSourceNeg (Ioc 0 b) w = weightedSourceNeg (Icc 0 b) w := by
  unfold weightedSourceNeg
  rw [sourceNeg_Ioc_zero_eq_sourceNeg_Icc_zero]

lemma weightedTarget_Ioc_zero_eq_weightedTarget_Icc_zero (b : ℝ) (w : ℝ → ENNReal) :
    weightedTarget (Ioc 0 b) w = weightedTarget (Icc 0 b) w := by
  unfold weightedTarget
  rw [target_Ioc_zero_eq_target_Icc_zero]

/-- Once the unweighted open window equality is actually available, measurable
weights transport through it without any new endpoint or restriction axiom. -/
theorem map_square_weightedSource_Ioc_of_unweighted
    (w : ℝ → ENNReal) (hw : Measurable w) (b : ℝ)
    (hbase : Measure.map squareMap (source (Ioc 0 b)) = target (Ioc 0 b)) :
    Measure.map squareMap (weightedSource (Ioc 0 b) w) =
      weightedTarget (Ioc 0 b) w := by
  unfold weightedSource weightedTarget
  rw [map_withDensity_comp (source (Ioc 0 b)) squareMap w measurable_squareMap hw, hbase]

theorem map_square_weightedSourceNeg_Ioc_of_unweighted
    (w : ℝ → ENNReal) (hw : Measurable w) (b : ℝ)
    (hbase : Measure.map squareMap (sourceNeg (Ioc 0 b)) = target (Ioc 0 b)) :
    Measure.map squareMap (weightedSourceNeg (Ioc 0 b) w) =
      weightedTarget (Ioc 0 b) w := by
  unfold weightedSourceNeg weightedTarget
  rw [map_withDensity_comp (sourceNeg (Ioc 0 b)) squareMap w measurable_squareMap hw, hbase]

/-- Open endpoint tagged positive branch, derived from an actual unweighted
open-window square transport. -/
theorem map_squareSign_source_Ioc_of_unweighted (b : ℝ)
    (hbase : Measure.map squareMap (source (Ioc 0 b)) = target (Ioc 0 b)) :
    Measure.map squareSignMap (source (Ioc 0 b)) =
      Measure.map tagPos (target (Ioc 0 b)) := by
  calc
    Measure.map squareSignMap (source (Ioc 0 b)) =
        Measure.map (tagPos ∘ squareMap) (source (Ioc 0 b)) := by
      apply Measure.map_congr
      apply Filter.Eventually.mono
        (ae_restrict_mem (measurableSet_Ioi.inter
          (measurableSet_Ioc.preimage measurable_squareMap)))
      intro x hx
      simp [squareSignMap, tagPos, Real.sign_of_pos hx.1]
    _ = Measure.map tagPos (Measure.map squareMap (source (Ioc 0 b))) :=
      (Measure.map_map measurable_tagPos measurable_squareMap).symm
    _ = Measure.map tagPos (target (Ioc 0 b)) := by rw [hbase]

/-- Open endpoint tagged negative branch, derived from an actual unweighted
open-window square transport. -/
theorem map_squareSign_sourceNeg_Ioc_of_unweighted (b : ℝ)
    (hbase : Measure.map squareMap (sourceNeg (Ioc 0 b)) = target (Ioc 0 b)) :
    Measure.map squareSignMap (sourceNeg (Ioc 0 b)) =
      Measure.map tagNeg (target (Ioc 0 b)) := by
  calc
    Measure.map squareSignMap (sourceNeg (Ioc 0 b)) =
        Measure.map (tagNeg ∘ squareMap) (sourceNeg (Ioc 0 b)) := by
      apply Measure.map_congr
      apply Filter.Eventually.mono
        (ae_restrict_mem (measurableSet_Iio.inter
          (measurableSet_Ioc.preimage measurable_squareMap)))
      intro x hx
      simp [squareSignMap, tagNeg, Real.sign_of_neg hx.1]
    _ = Measure.map tagNeg (Measure.map squareMap (sourceNeg (Ioc 0 b))) :=
      (Measure.map_map measurable_tagNeg measurable_squareMap).symm
    _ = Measure.map tagNeg (target (Ioc 0 b)) := by rw [hbase]

/-- The tagged two-branch weighted transport needs only the two actual
unweighted open-window equalities.  This theorem has no log-coordinate claim. -/
theorem map_squareSign_twoBranch_weightedSource_Ioc_of_unweighted
    (wp wn : ℝ → ENNReal) (hwp : Measurable wp) (hwn : Measurable wn) (b : ℝ)
    (hpos : Measure.map squareMap (source (Ioc 0 b)) = target (Ioc 0 b))
    (hneg : Measure.map squareMap (sourceNeg (Ioc 0 b)) = target (Ioc 0 b)) :
    Measure.map squareSignMap
      (weightedSource (Ioc 0 b) wp + weightedSourceNeg (Ioc 0 b) wn) =
      Measure.map tagPos (weightedTarget (Ioc 0 b) wp) +
        Measure.map tagNeg (weightedTarget (Ioc 0 b) wn) := by
  rw [Measure.map_add _ _ measurable_squareSignMap]
  calc
    Measure.map squareSignMap (weightedSource (Ioc 0 b) wp) +
        Measure.map squareSignMap (weightedSourceNeg (Ioc 0 b) wn) =
      (Measure.map squareSignMap (source (Ioc 0 b))).withDensity
          (fun z => wp z.1) +
        (Measure.map squareSignMap (sourceNeg (Ioc 0 b))).withDensity
          (fun z => wn z.1) := by
        congr 1
        · have h := map_withDensity_comp (source (Ioc 0 b)) squareSignMap
            (fun z => wp z.1) measurable_squareSignMap (hwp.comp measurable_fst)
          convert h using 1
          ext x
          rfl
        · have h := map_withDensity_comp (sourceNeg (Ioc 0 b)) squareSignMap
            (fun z => wn z.1) measurable_squareSignMap (hwn.comp measurable_fst)
          convert h using 1
          ext x
          rfl
    _ = (Measure.map tagPos (target (Ioc 0 b))).withDensity (fun z => wp z.1) +
        (Measure.map tagNeg (target (Ioc 0 b))).withDensity (fun z => wn z.1) := by
      rw [map_squareSign_source_Ioc_of_unweighted b hpos,
        map_squareSign_sourceNeg_Ioc_of_unweighted b hneg]
    _ = Measure.map tagPos (weightedTarget (Ioc 0 b) wp) +
        Measure.map tagNeg (weightedTarget (Ioc 0 b) wn) := by
      congr 1
      · symm
        have h := map_withDensity_comp (target (Ioc 0 b)) tagPos (fun z => wp z.1)
          measurable_tagPos (hwp.comp measurable_fst)
        convert h using 1
        ext x
        rfl
      · symm
        have h := map_withDensity_comp (target (Ioc 0 b)) tagNeg (fun z => wn z.1)
          measurable_tagNeg (hwn.comp measurable_fst)
        convert h using 1
        ext x
        rfl

end
end VPSP.R7OpenEndpointWeightedTransportAudit20260924

#print axioms VPSP.R7OpenEndpointWeightedTransportAudit20260924.source_Ioc_zero_eq_source_Icc_zero
#print axioms VPSP.R7OpenEndpointWeightedTransportAudit20260924.target_Ioc_zero_eq_target_Icc_zero
#print axioms VPSP.R7OpenEndpointWeightedTransportAudit20260924.map_square_weightedSource_Ioc_of_unweighted
#print axioms VPSP.R7OpenEndpointWeightedTransportAudit20260924.map_squareSign_twoBranch_weightedSource_Ioc_of_unweighted
