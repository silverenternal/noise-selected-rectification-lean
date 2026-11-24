import Research.NoiseSelectedRectification.R7PhysicalRawSquareBranchInterchange20260923
import Research.NoiseSelectedRectification.R7FiniteThreePieceTaggedSquareReassembly20260923

/-!
# R7 physical raw finite three-piece tagged-square reassembly

This finite-window atom composes the literal physical raw normal-skew COV with
the positive/negative/zero tagged-square reassembly.  It keeps the source set
as the exact preimage of the declared target three-piece square window.  The
zero fibre is removed only through the proved target-density nullity theorem.
No normalization, exhaustion, posterior, or total-variation assertion occurs.
-/
namespace VPSP.R7PhysicalRawThreePieceReassembly20260923

open MeasureTheory Set
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7PhysicalSourceBindBridge20260923
open VPSP.R7SkewBindConditionalTransport20260923
open VPSP.R7TargetBindDensityBridge20260923
open VPSP.R7PhysicalRawSquareBranchInterchange20260923
open VPSP.R7FiniteTargetTaggedSquareBranches20260923
open VPSP.R7FiniteThreePieceTaggedSquareReassembly20260923
open VPSP.R7FiniteJointWeightedTaggedSquareTransport20260923
noncomputable section

/-- Exact physical source preimage of the finite target three-piece square
window, retaining the Borel normal window `J`. -/
def r7SourceThreePieceSquarePreimage
    (L beta : ℝ) (J : Set ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  r7SourceNormalWindow L beta J ∩
    r7NormalSkewMap L beta ⁻¹' r7ThreePieceSquareWindow a b

lemma measurableSet_r7SourceThreePieceSquarePreimage
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) (a b : ℝ) :
    MeasurableSet (r7SourceThreePieceSquarePreimage L beta J a b) := by
  unfold r7SourceThreePieceSquarePreimage r7SourceNormalWindow
  exact (hJ.preimage (measurable_r7NormalScale L beta)).inter
    ((measurableSet_r7ThreePieceSquareWindow a b).preimage
      (measurable_r7NormalSkewMap L beta))

/-- The exact physical raw source restriction has finite mass. -/
theorem r7SourceThreePieceSquarePreimage_isFinite
    (L beta : ℝ) (J : Set ℝ) (a b : ℝ) :
    IsFiniteMeasure
      ((scalarPhysicalRawMeasure L beta).restrict
        (r7SourceThreePieceSquarePreimage L beta J a b)) := by
  letI : IsFiniteMeasure (scalarPhysicalRawMeasure L beta) :=
    scalarPhysicalRawMeasure_isFinite L beta
  infer_instance

/-- Normal-skew transport of the literal physical source preimage is exactly
its target joint-density three-piece restriction. -/
theorem map_r7RawThreePieceSquarePreimage_eq_targetThreePiece
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) (a b : ℝ) :
    Measure.map (r7NormalSkewMap L beta)
      ((scalarPhysicalRawMeasure L beta).restrict
        (r7SourceThreePieceSquarePreimage L beta J a b)) =
      ((volume.prod volume).withDensity (r7TargetJointDensity L beta J)).restrict
        (r7ThreePieceSquareWindow a b) := by
  rw [r7SourceThreePieceSquarePreimage, inter_comm, ← Measure.restrict_restrict]
  · rw [← Measure.restrict_map (measurable_r7NormalSkewMap L beta)
      (measurableSet_r7ThreePieceSquareWindow a b)]
    change (Measure.map (fun p : ℝ × ℝ =>
      (p.1, r7NormalScale L beta p.1 p.2))
      ((scalarPhysicalRawMeasure L beta).restrict (r7SourceNormalWindow L beta J))).restrict
        (r7ThreePieceSquareWindow a b) = _
    rw [map_r7RawNormalWindow_eq_targetJointDensity L beta J hJ]
  · exact (measurableSet_r7ThreePieceSquareWindow a b).preimage
      (measurable_r7NormalSkewMap L beta)

/-- The full finite physical raw three-piece composite transport reassembles
into precisely the two nonzero tagged square-coordinate branches.  The
third (zero) branch is present in the source/target restriction and disappears
only via its certified nullity. -/
theorem map_squareSignJointMap_map_r7RawThreePieceSquarePreimage_eq_twoTaggedBranches
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Measure.map squareSignJointMap
      (Measure.map (r7NormalSkewMap L beta)
        ((scalarPhysicalRawMeasure L beta).restrict
          (r7SourceThreePieceSquarePreimage L beta J a b))) =
      Measure.map tagPosJointMap (r7TargetSquareCoordinateBranch L beta J a b) +
        Measure.map tagNegJointMap (r7TargetSquareCoordinateBranch L beta J a b) := by
  rw [map_r7RawThreePieceSquarePreimage_eq_targetThreePiece L beta J hJ a b]
  exact map_r7TargetJointDensity_restrict_threePiece_eq_twoTaggedBranches
    L beta J hJ a b ha hab

end
end VPSP.R7PhysicalRawThreePieceReassembly20260923

#print axioms VPSP.R7PhysicalRawThreePieceReassembly20260923.map_r7RawThreePieceSquarePreimage_eq_targetThreePiece
#print axioms VPSP.R7PhysicalRawThreePieceReassembly20260923.map_squareSignJointMap_map_r7RawThreePieceSquarePreimage_eq_twoTaggedBranches
