import Research.NoiseSelectedRectification.R7FiniteWeightedSquareTransport20260923

/-!
# Finite weighted tagged square transport

This preserves both signs while transporting separate measurable square-coordinate
weights on the two finite inverse branches.
-/
namespace VPSP.R7FiniteWeightedTaggedSquareTransport20260923
open MeasureTheory Set
open VPSP.R7FinitePositiveBranchMap20260923
open VPSP.R7FiniteNegativeBranchMap20260923
open VPSP.R7FiniteTaggedSquareMap20260923
open VPSP.R7FiniteWeightedSquareTransport20260923
noncomputable section

def taggedWeight (w : ℝ → ENNReal) (z : ℝ × ℝ) : ENNReal := w z.1

theorem map_squareSign_weightedSource_Icc (w : ℝ → ENNReal) (hw : Measurable w)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Measure.map squareSignMap (weightedSource (Icc a b) w) =
      Measure.map tagPos (weightedTarget (Icc a b) w) := by
  unfold weightedSource weightedTarget
  calc
    Measure.map squareSignMap ((source (Icc a b)).withDensity (fun x => w (squareMap x))) =
        (Measure.map squareSignMap (source (Icc a b))).withDensity (fun z => w z.1) := by
      have h := map_withDensity_comp (source (Icc a b)) squareSignMap (fun z => w z.1)
        measurable_squareSignMap (hw.comp measurable_fst)
      convert h using 1
      · ext x
        rfl
    _ = (Measure.map tagPos (target (Icc a b))).withDensity (fun z => w z.1) := by
      rw [map_squareSign_source_Icc a b ha hab]
    _ = Measure.map tagPos ((target (Icc a b)).withDensity w) := by
      symm
      have h := map_withDensity_comp (target (Icc a b)) tagPos (fun z => w z.1)
        measurable_tagPos (hw.comp measurable_fst)
      convert h using 1
      · ext x
        rfl

theorem map_squareSign_weightedSourceNeg_Icc (w : ℝ → ENNReal) (hw : Measurable w)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Measure.map squareSignMap (weightedSourceNeg (Icc a b) w) =
      Measure.map tagNeg (weightedTarget (Icc a b) w) := by
  unfold weightedSourceNeg weightedTarget
  calc
    Measure.map squareSignMap ((sourceNeg (Icc a b)).withDensity (fun x => w (squareMap x))) =
        (Measure.map squareSignMap (sourceNeg (Icc a b))).withDensity (fun z => w z.1) := by
      have h := map_withDensity_comp (sourceNeg (Icc a b)) squareSignMap (fun z => w z.1)
        measurable_squareSignMap (hw.comp measurable_fst)
      convert h using 1
      · ext x
        rfl
    _ = (Measure.map tagNeg (target (Icc a b))).withDensity (fun z => w z.1) := by
      rw [map_squareSign_sourceNeg_Icc a b ha hab]
    _ = Measure.map tagNeg ((target (Icc a b)).withDensity w) := by
      symm
      have h := map_withDensity_comp (target (Icc a b)) tagNeg (fun z => w z.1)
        measurable_tagNeg (hw.comp measurable_fst)
      convert h using 1
      · ext x
        rfl

theorem map_squareSign_twoBranch_weightedSource_Icc
    (wp wn : ℝ → ENNReal) (hwp : Measurable wp) (hwn : Measurable wn)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Measure.map squareSignMap
      (weightedSource (Icc a b) wp + weightedSourceNeg (Icc a b) wn) =
      Measure.map tagPos (weightedTarget (Icc a b) wp) +
        Measure.map tagNeg (weightedTarget (Icc a b) wn) := by
  rw [Measure.map_add _ _ measurable_squareSignMap,
    map_squareSign_weightedSource_Icc wp hwp a b ha hab,
    map_squareSign_weightedSourceNeg_Icc wn hwn a b ha hab]
end
end VPSP.R7FiniteWeightedTaggedSquareTransport20260923

#print axioms VPSP.R7FiniteWeightedTaggedSquareTransport20260923.map_squareSign_weightedSource_Icc
#print axioms VPSP.R7FiniteWeightedTaggedSquareTransport20260923.map_squareSign_weightedSourceNeg_Icc
#print axioms VPSP.R7FiniteWeightedTaggedSquareTransport20260923.map_squareSign_twoBranch_weightedSource_Icc
