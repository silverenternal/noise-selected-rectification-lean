import Research.NoiseSelectedRectification.R7FiniteTargetTaggedSquareBranches20260923

/-!
# R7 physical raw normal-skew restriction/interchange on finite square branches

This atom applies the general measurable `restrict_map` theorem to the exact
physical normal-skew COV.  It identifies the literal source preimages of the
positive and negative finite square windows.  Both the Borel obligations and
finite-mass certificate are retained explicitly.  It is only a finite-window
raw-measure statement; it neither normalizes nor takes an exhaustion limit.
-/
namespace VPSP.R7PhysicalRawSquareBranchInterchange20260923

open MeasureTheory Set
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7PhysicalSourceBindBridge20260923
open VPSP.R7SkewBindConditionalTransport20260923
open VPSP.R7TargetBindDensityBridge20260923
open VPSP.R7FiniteTargetTaggedSquareBranches20260923
noncomputable section

/-- The normal-coordinate skew map used by the physical R7 transport. -/
def r7NormalSkewMap (L beta : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, r7NormalScale L beta p.1 p.2)

lemma measurable_r7NormalSkewMap (L beta : ℝ) :
    Measurable (r7NormalSkewMap L beta) := by
  unfold r7NormalSkewMap
  exact measurable_fst.prodMk (measurable_r7NormalScale L beta)

/-- Literal source set mapping into the positive finite target square branch,
while retaining the Borel normal window `J`. -/
def r7SourcePositiveSquareBranchPreimage
    (L beta : ℝ) (J : Set ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  r7SourceNormalWindow L beta J ∩
    r7NormalSkewMap L beta ⁻¹' r7PositiveSquareBranchSet a b

/-- Literal source set mapping into the negative finite target square branch,
while retaining the Borel normal window `J`. -/
def r7SourceNegativeSquareBranchPreimage
    (L beta : ℝ) (J : Set ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  r7SourceNormalWindow L beta J ∩
    r7NormalSkewMap L beta ⁻¹' r7NegativeSquareBranchSet a b

lemma measurableSet_r7SourcePositiveSquareBranchPreimage
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) (a b : ℝ) :
    MeasurableSet (r7SourcePositiveSquareBranchPreimage L beta J a b) := by
  unfold r7SourcePositiveSquareBranchPreimage r7SourceNormalWindow
  exact (hJ.preimage (measurable_r7NormalScale L beta)).inter
    ((measurableSet_r7PositiveSquareBranchSet a b).preimage
      (measurable_r7NormalSkewMap L beta))

lemma measurableSet_r7SourceNegativeSquareBranchPreimage
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) (a b : ℝ) :
    MeasurableSet (r7SourceNegativeSquareBranchPreimage L beta J a b) := by
  unfold r7SourceNegativeSquareBranchPreimage r7SourceNormalWindow
  exact (hJ.preimage (measurable_r7NormalScale L beta)).inter
    ((measurableSet_r7NegativeSquareBranchSet a b).preimage
      (measurable_r7NormalSkewMap L beta))

/-- The positive branch source restriction is finite, inherited from the
literal physical raw measure. -/
theorem r7SourcePositiveSquareBranchPreimage_isFinite
    (L beta : ℝ) (J : Set ℝ) (a b : ℝ) :
    IsFiniteMeasure
      ((scalarPhysicalRawMeasure L beta).restrict
        (r7SourcePositiveSquareBranchPreimage L beta J a b)) := by
  letI : IsFiniteMeasure (scalarPhysicalRawMeasure L beta) :=
    scalarPhysicalRawMeasure_isFinite L beta
  infer_instance

/-- The negative branch source restriction is finite, inherited from the
literal physical raw measure. -/
theorem r7SourceNegativeSquareBranchPreimage_isFinite
    (L beta : ℝ) (J : Set ℝ) (a b : ℝ) :
    IsFiniteMeasure
      ((scalarPhysicalRawMeasure L beta).restrict
        (r7SourceNegativeSquareBranchPreimage L beta J a b)) := by
  letI : IsFiniteMeasure (scalarPhysicalRawMeasure L beta) :=
    scalarPhysicalRawMeasure_isFinite L beta
  infer_instance

/-- Restricting the physical raw normal-window law to the exact preimage of
its positive finite square branch commutes with the normal skew pushforward. -/
theorem map_r7RawPositiveSquareBranchPreimage_eq_targetBranch
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J)
    (a b : ℝ) :
    Measure.map (r7NormalSkewMap L beta)
      ((scalarPhysicalRawMeasure L beta).restrict
        (r7SourcePositiveSquareBranchPreimage L beta J a b)) =
      r7TargetPositiveSquareBranch L beta J a b := by
  rw [r7SourcePositiveSquareBranchPreimage, inter_comm, ← Measure.restrict_restrict]
  · rw [← Measure.restrict_map (measurable_r7NormalSkewMap L beta)
      (measurableSet_r7PositiveSquareBranchSet a b)]
    change (Measure.map (fun p : ℝ × ℝ =>
      (p.1, r7NormalScale L beta p.1 p.2))
      ((scalarPhysicalRawMeasure L beta).restrict (r7SourceNormalWindow L beta J))).restrict
        (r7PositiveSquareBranchSet a b) = _
    rw [map_r7RawNormalWindow_eq_targetJointDensity L beta J hJ]
    exact (r7TargetPositiveSquareBranch_eq_restrict_targetDensity L beta J a b).symm
  · exact (measurableSet_r7PositiveSquareBranchSet a b).preimage
      (measurable_r7NormalSkewMap L beta)

/-- Restricting the physical raw normal-window law to the exact preimage of
its negative finite square branch commutes with the normal skew pushforward. -/
theorem map_r7RawNegativeSquareBranchPreimage_eq_targetBranch
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J)
    (a b : ℝ) :
    Measure.map (r7NormalSkewMap L beta)
      ((scalarPhysicalRawMeasure L beta).restrict
        (r7SourceNegativeSquareBranchPreimage L beta J a b)) =
      r7TargetNegativeSquareBranch L beta J a b := by
  rw [r7SourceNegativeSquareBranchPreimage, inter_comm, ← Measure.restrict_restrict]
  · rw [← Measure.restrict_map (measurable_r7NormalSkewMap L beta)
      (measurableSet_r7NegativeSquareBranchSet a b)]
    change (Measure.map (fun p : ℝ × ℝ =>
      (p.1, r7NormalScale L beta p.1 p.2))
      ((scalarPhysicalRawMeasure L beta).restrict (r7SourceNormalWindow L beta J))).restrict
        (r7NegativeSquareBranchSet a b) = _
    rw [map_r7RawNormalWindow_eq_targetJointDensity L beta J hJ]
    exact (r7TargetNegativeSquareBranch_eq_restrict_targetDensity L beta J a b).symm
  · exact (measurableSet_r7NegativeSquareBranchSet a b).preimage
      (measurable_r7NormalSkewMap L beta)

/-- After normal-skew transport, the positive physical raw finite branch has
its certified tagged-square image.  The conditions `0 < a` and `a ≤ b` are
exactly those required by the existing finite square COV. -/
theorem map_squareSignJointMap_map_r7RawPositiveSquareBranchPreimage
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Measure.map VPSP.R7FiniteJointWeightedTaggedSquareTransport20260923.squareSignJointMap
      (Measure.map (r7NormalSkewMap L beta)
        ((scalarPhysicalRawMeasure L beta).restrict
          (r7SourcePositiveSquareBranchPreimage L beta J a b))) =
      Measure.map VPSP.R7FiniteJointWeightedTaggedSquareTransport20260923.tagPosJointMap
        (r7TargetSquareCoordinateBranch L beta J a b) := by
  rw [map_r7RawPositiveSquareBranchPreimage_eq_targetBranch L beta J hJ a b]
  exact map_r7TargetPositiveSquareBranch_Icc L beta J hJ a b ha hab

/-- The negative physical raw finite branch has the corresponding negative
sign-tagged square image after normal-skew transport. -/
theorem map_squareSignJointMap_map_r7RawNegativeSquareBranchPreimage
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Measure.map VPSP.R7FiniteJointWeightedTaggedSquareTransport20260923.squareSignJointMap
      (Measure.map (r7NormalSkewMap L beta)
        ((scalarPhysicalRawMeasure L beta).restrict
          (r7SourceNegativeSquareBranchPreimage L beta J a b))) =
      Measure.map VPSP.R7FiniteJointWeightedTaggedSquareTransport20260923.tagNegJointMap
        (r7TargetSquareCoordinateBranch L beta J a b) := by
  rw [map_r7RawNegativeSquareBranchPreimage_eq_targetBranch L beta J hJ a b]
  exact map_r7TargetNegativeSquareBranch_Icc L beta J hJ a b ha hab

/-- The exact positive target finite branch has finite mass.  The proof uses
only the already-certified finite raw physical measure and the measurable
normal skew map. -/
theorem r7TargetPositiveSquareBranch_isFinite
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) (a b : ℝ) :
    IsFiniteMeasure (r7TargetPositiveSquareBranch L beta J a b) := by
  rw [← map_r7RawPositiveSquareBranchPreimage_eq_targetBranch L beta J hJ a b]
  letI : IsFiniteMeasure
      ((scalarPhysicalRawMeasure L beta).restrict
        (r7SourcePositiveSquareBranchPreimage L beta J a b)) :=
    r7SourcePositiveSquareBranchPreimage_isFinite L beta J a b
  exact Measure.isFiniteMeasure_map _ _

/-- The exact negative target finite branch has finite mass. -/
theorem r7TargetNegativeSquareBranch_isFinite
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) (a b : ℝ) :
    IsFiniteMeasure (r7TargetNegativeSquareBranch L beta J a b) := by
  rw [← map_r7RawNegativeSquareBranchPreimage_eq_targetBranch L beta J hJ a b]
  letI : IsFiniteMeasure
      ((scalarPhysicalRawMeasure L beta).restrict
        (r7SourceNegativeSquareBranchPreimage L beta J a b)) :=
    r7SourceNegativeSquareBranchPreimage_isFinite L beta J a b
  exact Measure.isFiniteMeasure_map _ _

end
end VPSP.R7PhysicalRawSquareBranchInterchange20260923

#print axioms VPSP.R7PhysicalRawSquareBranchInterchange20260923.map_r7RawPositiveSquareBranchPreimage_eq_targetBranch
#print axioms VPSP.R7PhysicalRawSquareBranchInterchange20260923.map_r7RawNegativeSquareBranchPreimage_eq_targetBranch
