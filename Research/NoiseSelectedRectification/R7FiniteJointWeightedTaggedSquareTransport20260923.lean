import Research.NoiseSelectedRectification.R7FiniteWeightedTaggedSquareTransport20260923

/-!
# Finite jointly weighted tagged square transport

This is the product-coordinate version of the finite tagged square change of
variables.  Its density may depend jointly on the square coordinate and an
unchanged auxiliary real coordinate.  The result is stated separately from the
one-dimensional `w (x^2)` transport, so it can be used for finite normal
windows without discarding their joint dependence.
-/
namespace VPSP.R7FiniteJointWeightedTaggedSquareTransport20260923
open MeasureTheory Set
open VPSP.R7FinitePositiveBranchMap20260923
open VPSP.R7FiniteNegativeBranchMap20260923
open VPSP.R7IccFinitePositiveBranch20260923
open VPSP.R7FiniteTaggedSquareMap20260923
open VPSP.R7FiniteWeightedSquareTransport20260923
noncomputable section

/-- Square/sign on the first coordinate, retaining an auxiliary coordinate. -/
def squareSignJointMap (z : ℝ × ℝ) : (ℝ × ℝ) × ℝ := (squareSignMap z.1, z.2)
def tagPosJointMap (z : ℝ × ℝ) : (ℝ × ℝ) × ℝ := (tagPos z.1, z.2)
def tagNegJointMap (z : ℝ × ℝ) : (ℝ × ℝ) × ℝ := (tagNeg z.1, z.2)

lemma measurable_squareSignJointMap : Measurable squareSignJointMap :=
  (measurable_squareSignMap.comp measurable_fst).prodMk measurable_snd
lemma measurable_tagPosJointMap : Measurable tagPosJointMap :=
  (measurable_tagPos.comp measurable_fst).prodMk measurable_snd
lemma measurable_tagNegJointMap : Measurable tagNegJointMap :=
  (measurable_tagNeg.comp measurable_fst).prodMk measurable_snd

/-- A jointly measurable weight pulled back through the positive square branch. -/
def jointWeightedSource (J : Set ℝ) (ν : Measure ℝ) (w : ℝ × ℝ → ENNReal) :
    Measure (ℝ × ℝ) :=
  ((source J).prod ν).withDensity (fun z => w (squareMap z.1, z.2))

def jointWeightedSourceNeg (J : Set ℝ) (ν : Measure ℝ) (w : ℝ × ℝ → ENNReal) :
    Measure (ℝ × ℝ) :=
  ((sourceNeg J).prod ν).withDensity (fun z => w (squareMap z.1, z.2))

def jointWeightedTarget (J : Set ℝ) (ν : Measure ℝ) (w : ℝ × ℝ → ENNReal) :
    Measure (ℝ × ℝ) := ((target J).prod ν).withDensity w

lemma map_squareSignJoint_source_prod_Icc (ν : Measure ℝ) [SFinite ν]
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Measure.map squareSignJointMap ((source (Icc a b)).prod ν) =
      Measure.map tagPosJointMap ((target (Icc a b)).prod ν) := by
  haveI : IsFiniteMeasure (source (Icc a b)) :=
    ⟨lt_top_iff_ne_top.mpr (source_Icc_ne_top a b (le_trans (le_of_lt ha) hab))⟩
  haveI : IsFiniteMeasure (target (Icc a b)) := ⟨lt_top_iff_ne_top.mpr (target_Icc_ne_top a b ha)⟩
  change Measure.map (Prod.map squareSignMap id) ((source (Icc a b)).prod ν) =
    Measure.map (Prod.map tagPos id) ((target (Icc a b)).prod ν)
  rw [← Measure.map_prod_map (source (Icc a b)) ν measurable_squareSignMap measurable_id,
    map_squareSign_source_Icc a b ha hab,
    ← Measure.map_prod_map (target (Icc a b)) ν measurable_tagPos measurable_id]

lemma map_squareSignJoint_sourceNeg_prod_Icc (ν : Measure ℝ) [SFinite ν]
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Measure.map squareSignJointMap ((sourceNeg (Icc a b)).prod ν) =
      Measure.map tagNegJointMap ((target (Icc a b)).prod ν) := by
  haveI : IsFiniteMeasure (sourceNeg (Icc a b)) :=
    ⟨lt_top_iff_ne_top.mpr (sourceNeg_Icc_ne_top a b (le_trans (le_of_lt ha) hab))⟩
  haveI : IsFiniteMeasure (target (Icc a b)) := ⟨lt_top_iff_ne_top.mpr (target_Icc_ne_top a b ha)⟩
  change Measure.map (Prod.map squareSignMap id) ((sourceNeg (Icc a b)).prod ν) =
    Measure.map (Prod.map tagNeg id) ((target (Icc a b)).prod ν)
  rw [← Measure.map_prod_map (sourceNeg (Icc a b)) ν measurable_squareSignMap measurable_id,
    map_squareSign_sourceNeg_Icc a b ha hab,
    ← Measure.map_prod_map (target (Icc a b)) ν measurable_tagNeg measurable_id]

/-- Positive finite branch with a weight `w (x², u)` that is jointly measurable
in the square and auxiliary coordinates. -/
theorem map_squareSignJoint_jointWeightedSource_Icc (ν : Measure ℝ) [SFinite ν]
    (w : ℝ × ℝ → ENNReal) (hw : Measurable w)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Measure.map squareSignJointMap (jointWeightedSource (Icc a b) ν w) =
      Measure.map tagPosJointMap (jointWeightedTarget (Icc a b) ν w) := by
  unfold jointWeightedSource jointWeightedTarget
  calc
    Measure.map squareSignJointMap
        (((source (Icc a b)).prod ν).withDensity (fun z => w (squareMap z.1, z.2))) =
      (Measure.map squareSignJointMap ((source (Icc a b)).prod ν)).withDensity
        (fun z => w (z.1.1, z.2)) := by
      have h := map_withDensity_comp ((source (Icc a b)).prod ν) squareSignJointMap
        (fun z : (ℝ × ℝ) × ℝ => w (z.1.1, z.2)) measurable_squareSignJointMap
        (hw.comp (measurable_fst.comp measurable_fst |>.prodMk measurable_snd))
      convert h using 1
      ext z
      rfl
    _ = (Measure.map tagPosJointMap ((target (Icc a b)).prod ν)).withDensity
        (fun z => w (z.1.1, z.2)) := by rw [map_squareSignJoint_source_prod_Icc ν a b ha hab]
    _ = Measure.map tagPosJointMap (((target (Icc a b)).prod ν).withDensity w) := by
      symm
      have h := map_withDensity_comp ((target (Icc a b)).prod ν) tagPosJointMap
        (fun z : (ℝ × ℝ) × ℝ => w (z.1.1, z.2)) measurable_tagPosJointMap
        (hw.comp (measurable_fst.comp measurable_fst |>.prodMk measurable_snd))
      convert h using 1
      ext z
      rfl

/-- Negative finite branch with a jointly measurable `w (x², u)`. -/
theorem map_squareSignJoint_jointWeightedSourceNeg_Icc (ν : Measure ℝ) [SFinite ν]
    (w : ℝ × ℝ → ENNReal) (hw : Measurable w)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Measure.map squareSignJointMap (jointWeightedSourceNeg (Icc a b) ν w) =
      Measure.map tagNegJointMap (jointWeightedTarget (Icc a b) ν w) := by
  unfold jointWeightedSourceNeg jointWeightedTarget
  calc
    Measure.map squareSignJointMap
        (((sourceNeg (Icc a b)).prod ν).withDensity (fun z => w (squareMap z.1, z.2))) =
      (Measure.map squareSignJointMap ((sourceNeg (Icc a b)).prod ν)).withDensity
        (fun z => w (z.1.1, z.2)) := by
      have h := map_withDensity_comp ((sourceNeg (Icc a b)).prod ν) squareSignJointMap
        (fun z : (ℝ × ℝ) × ℝ => w (z.1.1, z.2)) measurable_squareSignJointMap
        (hw.comp (measurable_fst.comp measurable_fst |>.prodMk measurable_snd))
      convert h using 1
      ext z
      rfl
    _ = (Measure.map tagNegJointMap ((target (Icc a b)).prod ν)).withDensity
        (fun z => w (z.1.1, z.2)) := by rw [map_squareSignJoint_sourceNeg_prod_Icc ν a b ha hab]
    _ = Measure.map tagNegJointMap (((target (Icc a b)).prod ν).withDensity w) := by
      symm
      have h := map_withDensity_comp ((target (Icc a b)).prod ν) tagNegJointMap
        (fun z : (ℝ × ℝ) × ℝ => w (z.1.1, z.2)) measurable_tagNegJointMap
        (hw.comp (measurable_fst.comp measurable_fst |>.prodMk measurable_snd))
      convert h using 1
      ext z
      rfl

end
end VPSP.R7FiniteJointWeightedTaggedSquareTransport20260923

#print axioms VPSP.R7FiniteJointWeightedTaggedSquareTransport20260923.map_squareSignJoint_jointWeightedSource_Icc
#print axioms VPSP.R7FiniteJointWeightedTaggedSquareTransport20260923.map_squareSignJoint_jointWeightedSourceNeg_Icc
