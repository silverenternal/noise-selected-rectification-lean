import Research.NoiseSelectedRectification.R7TargetBindDensityBridge20260923
import Research.NoiseSelectedRectification.R7FiniteJointWeightedTaggedSquareTransport20260923

/-!
# R7 finite tagged-square branches of the literal target bind

This atom applies the jointly weighted finite square transport to the exact
Lebesgue density of the R7 rescaled target bind.  The target side retains the
square-coordinate Jacobian built into `target`; consequently its density is
`r7TargetJointSquareDensity` *with respect to `target.prod volume`, not with
respect to `volume.prod volume`.
-/
namespace VPSP.R7FiniteTargetTaggedSquareBranches20260923
open MeasureTheory Set
open VPSP.R7TargetBindDensityBridge20260923
open VPSP.R7FinitePositiveBranchMap20260923
open VPSP.R7FiniteNegativeBranchMap20260923
open VPSP.R7FiniteJointWeightedTaggedSquareTransport20260923
noncomputable section

/-- Positive finite square branch as a Borel set of the target bind coordinates. -/
def r7PositiveSquareBranchSet (a b : ℝ) : Set (ℝ × ℝ) :=
  (Ioi (0 : ℝ) ∩ squareMap ⁻¹' Icc a b) ×ˢ Set.univ

/-- Negative finite square branch as a Borel set of the target bind coordinates. -/
def r7NegativeSquareBranchSet (a b : ℝ) : Set (ℝ × ℝ) :=
  (Iio (0 : ℝ) ∩ squareMap ⁻¹' Icc a b) ×ˢ Set.univ

lemma measurableSet_r7PositiveSquareBranchSet (a b : ℝ) :
    MeasurableSet (r7PositiveSquareBranchSet a b) := by
  unfold r7PositiveSquareBranchSet
  exact (measurableSet_Ioi.inter (measurableSet_Icc.preimage measurable_squareMap)).prod MeasurableSet.univ

lemma measurableSet_r7NegativeSquareBranchSet (a b : ℝ) :
    MeasurableSet (r7NegativeSquareBranchSet a b) := by
  unfold r7NegativeSquareBranchSet
  exact (measurableSet_Iio.inter (measurableSet_Icc.preimage measurable_squareMap)).prod MeasurableSet.univ

/-- Composition of the physical raw normal-window COV with the target-density
bridge.  This is the exact common measure convention from which the finite
square branches below are restricted. -/
theorem map_r7RawNormalWindow_eq_targetJointDensity
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) :
    Measure.map (fun p : ℝ × ℝ =>
      (p.1, VPSP.R7SkewBindConditionalTransport20260923.r7NormalScale L beta p.1 p.2))
      ((VPSP.R7ScalarPhysicalPosteriorObjects20260923.scalarPhysicalRawMeasure L beta).restrict
        (VPSP.R7PhysicalSourceBindBridge20260923.r7SourceNormalWindow L beta J)) =
      (volume.prod volume).withDensity (r7TargetJointDensity L beta J) := by
  rw [VPSP.R7PhysicalSourceBindBridge20260923.map_r7_raw_restrict_normal_skew_eq_target_bind
    L beta J hJ]
  exact r7_target_bind_eq_withDensity_joint L beta J hJ

/-- The finite positive square branch of the exact target-bind Lebesgue
 density, before the square/sign map. -/
def r7TargetPositiveSquareBranch (L beta : ℝ) (J : Set ℝ) (a b : ℝ) :
    Measure (ℝ × ℝ) :=
  jointWeightedSource (Icc a b) volume
    (Function.uncurry (r7TargetJointSquareDensity L beta J))

/-- The finite negative square branch of the exact target-bind Lebesgue
 density, before the square/sign map. -/
def r7TargetNegativeSquareBranch (L beta : ℝ) (J : Set ℝ) (a b : ℝ) :
    Measure (ℝ × ℝ) :=
  jointWeightedSourceNeg (Icc a b) volume
    (Function.uncurry (r7TargetJointSquareDensity L beta J))

/-- The common square-coordinate target measure.  Its first-coordinate base
is `target (Icc a b)`, hence already contains the square Jacobian. -/
def r7TargetSquareCoordinateBranch (L beta : ℝ) (J : Set ℝ) (a b : ℝ) :
    Measure (ℝ × ℝ) :=
  jointWeightedTarget (Icc a b) volume
    (Function.uncurry (r7TargetJointSquareDensity L beta J))

/-- On a positive finite square window, the literal target-bind density has a
certified sign-tagged square pushforward. -/
theorem map_r7TargetPositiveSquareBranch_Icc
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Measure.map squareSignJointMap (r7TargetPositiveSquareBranch L beta J a b) =
      Measure.map tagPosJointMap (r7TargetSquareCoordinateBranch L beta J a b) := by
  exact map_squareSignJoint_jointWeightedSource_Icc volume
    (Function.uncurry (r7TargetJointSquareDensity L beta J))
    (measurable_r7TargetJointSquareDensity L beta J hJ) a b ha hab

/-- On a negative finite square window, the literal target-bind density has a
certified sign-tagged square pushforward. -/
theorem map_r7TargetNegativeSquareBranch_Icc
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Measure.map squareSignJointMap (r7TargetNegativeSquareBranch L beta J a b) =
      Measure.map tagNegJointMap (r7TargetSquareCoordinateBranch L beta J a b) := by
  exact map_squareSignJoint_jointWeightedSourceNeg_Icc volume
    (Function.uncurry (r7TargetJointSquareDensity L beta J))
    (measurable_r7TargetJointSquareDensity L beta J hJ) a b ha hab

/-- The two explicit nonzero finite branches reassemble as a sum only after
retaining the positive and negative tags. -/
theorem map_r7TargetTwoSquareBranches_Icc
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Measure.map squareSignJointMap
      (r7TargetPositiveSquareBranch L beta J a b +
        r7TargetNegativeSquareBranch L beta J a b) =
      Measure.map tagPosJointMap (r7TargetSquareCoordinateBranch L beta J a b) +
        Measure.map tagNegJointMap (r7TargetSquareCoordinateBranch L beta J a b) := by
  rw [Measure.map_add _ _ measurable_squareSignJointMap,
    map_r7TargetPositiveSquareBranch_Icc L beta J hJ a b ha hab,
    map_r7TargetNegativeSquareBranch_Icc L beta J hJ a b ha hab]

/-- The positive branch is literally the exact target-bind density restricted
to its positive finite square window.  This aligns the product-Lebesgue
convention of the target bridge with the `source.prod volume` convention of
the square transport. -/
lemma r7TargetPositiveSquareBranch_eq_restrict_targetDensity
    (L beta : ℝ) (J : Set ℝ) (a b : ℝ) :
    r7TargetPositiveSquareBranch L beta J a b =
      ((volume.prod volume).withDensity (r7TargetJointDensity L beta J)).restrict
        (r7PositiveSquareBranchSet a b) := by
  unfold r7TargetPositiveSquareBranch jointWeightedSource source
    r7PositiveSquareBranchSet
  have hprod :
      ((volume : Measure ℝ).restrict (Ioi (0 : ℝ) ∩ squareMap ⁻¹' Icc a b)).prod (volume : Measure ℝ) =
        ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
          ((Ioi (0 : ℝ) ∩ squareMap ⁻¹' Icc a b) ×ˢ Set.univ) := by
    calc
      _ = ((volume : Measure ℝ).restrict (Ioi (0 : ℝ) ∩ squareMap ⁻¹' Icc a b)).prod
          ((volume : Measure ℝ).restrict Set.univ) := by rw [Measure.restrict_univ]
      _ = _ := Measure.prod_restrict (Ioi (0 : ℝ) ∩ squareMap ⁻¹' Icc a b) Set.univ
  rw [hprod]
  rw [← restrict_withDensity (measurableSet_Ioi.inter
    (measurableSet_Icc.preimage measurable_squareMap) |>.prod MeasurableSet.univ)]
  congr 1

/-- The negative branch is the corresponding restriction of the exact target
bind density. -/
lemma r7TargetNegativeSquareBranch_eq_restrict_targetDensity
    (L beta : ℝ) (J : Set ℝ) (a b : ℝ) :
    r7TargetNegativeSquareBranch L beta J a b =
      ((volume.prod volume).withDensity (r7TargetJointDensity L beta J)).restrict
        (r7NegativeSquareBranchSet a b) := by
  unfold r7TargetNegativeSquareBranch jointWeightedSourceNeg sourceNeg
    r7NegativeSquareBranchSet
  have hprod :
      ((volume : Measure ℝ).restrict (Iio (0 : ℝ) ∩ squareMap ⁻¹' Icc a b)).prod (volume : Measure ℝ) =
        ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
          ((Iio (0 : ℝ) ∩ squareMap ⁻¹' Icc a b) ×ˢ Set.univ) := by
    calc
      _ = ((volume : Measure ℝ).restrict (Iio (0 : ℝ) ∩ squareMap ⁻¹' Icc a b)).prod
          ((volume : Measure ℝ).restrict Set.univ) := by rw [Measure.restrict_univ]
      _ = _ := Measure.prod_restrict (Iio (0 : ℝ) ∩ squareMap ⁻¹' Icc a b) Set.univ
  rw [hprod]
  rw [← restrict_withDensity (measurableSet_Iio.inter
    (measurableSet_Icc.preimage measurable_squareMap) |>.prod MeasurableSet.univ)]
  congr 1

end
end VPSP.R7FiniteTargetTaggedSquareBranches20260923

#print axioms VPSP.R7FiniteTargetTaggedSquareBranches20260923.map_r7TargetTwoSquareBranches_Icc
