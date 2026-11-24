import Research.NoiseSelectedRectification.R7EscapeNormalMarginalFubini20260924

/-!
# R7 branchwise square-to-escape coordinate middleware

This module records the exact *finite-window branch transport* and elementary
one-dimensional coordinate algebra for
`(t, sign) ↦ (Bool, log (1+t) / A)`.  It closes neither the unbounded
change-of-variables theorem nor a density formula relative to
`count × volume`: those require an actual measure-level log substitution,
including its Jacobian, after the normal marginal has been identified.

The zero fibre is isolated explicitly.  On every prior finite square window
`Icc a b` with `0 < a`, it is absent; globally it is only the square-source
point `x = 0`, hence volume-null.  This prevents silently discarding it.
-/

namespace VPSP.R7EscapeBranchJacobian20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.R7ConventionalEscapeCoordinateReference20260924
open VPSP.R7EscapeNormalMarginalFubini20260924
open VPSP.R7FinitePositiveBranchMap20260923
open VPSP.R7FiniteNegativeBranchMap20260923
open VPSP.R7FiniteTaggedSquareMap20260923
noncomputable section

/-- The scalar part of the escape map. -/
def escapeScalar (A t : ℝ) : ℝ := Real.log (1 + t) / A

/-- Its algebraic inverse on the natural domain `t > -1`. -/
def unescapeScalar (A y : ℝ) : ℝ := Real.exp (A * y) - 1

lemma escapeScalar_unescape (A y : ℝ) (hA : A ≠ 0) :
    escapeScalar A (unescapeScalar A y) = y := by
  unfold escapeScalar unescapeScalar
  have hp : 0 < Real.exp (A * y) := Real.exp_pos _
  rw [show 1 + (Real.exp (A * y) - 1) = Real.exp (A * y) by ring,
    Real.log_exp]
  field_simp

lemma unescapeScalar_escape (A t : ℝ) (hA : A ≠ 0) (ht : -1 < t) :
    unescapeScalar A (escapeScalar A t) = t := by
  unfold escapeScalar unescapeScalar
  have hpos : 0 < 1 + t := by linarith
  rw [show A * (Real.log (1 + t) / A) = Real.log (1 + t) by field_simp,
    Real.exp_log hpos]
  ring

/-- The local scalar Jacobian.  This is pointwise differential data only; it
is deliberately not used as an unproved global CoV formula. -/
lemma hasDerivAt_escapeScalar (A t : ℝ) (_hA : A ≠ 0) (ht : -1 < t) :
    HasDerivAt (escapeScalar A) ((1 + t)⁻¹ / A) t := by
  unfold escapeScalar
  have hne : 1 + t ≠ 0 := ne_of_gt (by linarith)
  simpa [one_div] using
    ((Real.hasDerivAt_log hne).comp t ((hasDerivAt_id t).const_add 1)).div_const A

lemma hasDerivAt_unescapeScalar (A y : ℝ) :
    HasDerivAt (unescapeScalar A) (A * Real.exp (A * y)) y := by
  unfold unescapeScalar
  simpa [mul_comm] using
    ((Real.hasDerivAt_exp (A * y)).comp y (hasDerivAt_const_mul A)).sub_const 1

lemma escapeScalar_eq_zero_iff (A t : ℝ) (hA : A ≠ 0) (ht : -1 < t) :
    escapeScalar A t = 0 ↔ t = 0 := by
  constructor
  · intro h
    have hlog : Real.log (1 + t) = 0 := by
      apply (div_eq_zero_iff).mp h |>.resolve_right hA
    have hpos : 0 < 1 + t := by linarith
    have : 1 + t = 1 := by
      rw [← Real.exp_log hpos, hlog, Real.exp_zero]
    linarith
  · rintro rfl
    norm_num [escapeScalar]

/-- Positive and negative tagged finite branches, expressed directly in escape
coordinates. -/
def escapePosBranch (A : ℝ) : ℝ → EscapeSign × ℝ :=
  fun t => (true, escapeScalar A t)

def escapeNegBranch (A : ℝ) : ℝ → EscapeSign × ℝ :=
  fun t => (false, escapeScalar A t)

lemma escapeBaseMap_tagPos (A t : ℝ) :
    escapeBaseMap A (tagPos t) = escapePosBranch A t := by
  simp [escapeBaseMap, tagPos, escapePosBranch, escapeScalar, discreteSign]

lemma escapeBaseMap_tagNeg (A t : ℝ) :
    escapeBaseMap A (tagNeg t) = escapeNegBranch A t := by
  simp [escapeBaseMap, tagNeg, escapeNegBranch, escapeScalar, discreteSign]

lemma measurable_escapePosBranch (A : ℝ) : Measurable (escapePosBranch A) := by
  unfold escapePosBranch escapeScalar
  exact Measurable.prodMk measurable_const
    ((Real.measurable_log.comp (measurable_const.add measurable_id)).div measurable_const)

lemma measurable_escapeNegBranch (A : ℝ) : Measurable (escapeNegBranch A) := by
  unfold escapeNegBranch escapeScalar
  exact Measurable.prodMk measurable_const
    ((Real.measurable_log.comp (measurable_const.add measurable_id)).div measurable_const)

/-- Exact branchwise reference transport already justified by the finite
square-coordinate CoV theorem.  It identifies the post-log branch reference
as a pushforward of the *actual Jacobian-weighted square reference*, without
replacing it by `escapeReference`. -/
theorem map_escapeBaseMap_squareSign_source_Icc (A a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Measure.map (escapeBaseMap A) (Measure.map squareSignMap (source (Icc a b))) =
      Measure.map (escapePosBranch A) (target (Icc a b)) := by
  rw [map_squareSign_source_Icc a b ha hab]
  rw [Measure.map_map (measurable_escapeBaseMap A) measurable_tagPos]
  apply Measure.map_congr
  filter_upwards [] with t
  exact escapeBaseMap_tagPos A t

theorem map_escapeBaseMap_squareSign_sourceNeg_Icc (A a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Measure.map (escapeBaseMap A) (Measure.map squareSignMap (sourceNeg (Icc a b))) =
      Measure.map (escapeNegBranch A) (target (Icc a b)) := by
  rw [map_squareSign_sourceNeg_Icc a b ha hab]
  rw [Measure.map_map (measurable_escapeBaseMap A) measurable_tagNeg]
  apply Measure.map_congr
  filter_upwards [] with t
  exact escapeBaseMap_tagNeg A t

/-- On separated finite coordinate windows, the zero escape fibre is empty.
This is a set-level fact, so no implicit null-set convention is involved. -/
lemma escapePosBranch_zero_fibre_empty_Icc (A a b : ℝ) (hA : A ≠ 0)
    (ha : 0 < a) :
    {t | escapePosBranch A t ∈ (Set.univ ×ˢ ({0} : Set ℝ))} ∩ Icc a b = ∅ := by
  ext t
  constructor
  · intro ht
    have ht' : escapeScalar A t = 0 ∧ t ∈ Icc a b := by
      simpa [escapePosBranch] using ht
    have ht0 : t = 0 := (escapeScalar_eq_zero_iff A t hA (by linarith [ht'.2.1])).mp ht'.1
    linarith [ht'.2.1]
  · simp

/-- The unseparated zero fibre of the literal square source is exactly the
single source point zero. -/
lemma square_escape_zero_fibre (A : ℝ) (hA : A ≠ 0) :
    {x | (escapeBaseMap A (squareSignMap x)).2 = 0} = ({0} : Set ℝ) := by
  ext x
  change escapeScalar A (x ^ 2) = 0 ↔ x = 0
  rw [escapeScalar_eq_zero_iff A (x ^ 2) hA (by nlinarith [sq_nonneg x])]
  exact sq_eq_zero_iff

/-- Under the actual square/sign base reference, the unseparated zero escape
fibre is null.  This only disposes of that single fibre; it supplies no
logarithmic change-of-variables density. -/
lemma squareSign_escape_zero_fibre (A : ℝ) (hA : A ≠ 0) :
    (escapeBaseMap A ∘ squareSignMap) ⁻¹' (Set.univ ×ˢ ({0} : Set ℝ)) = ({0} : Set ℝ) := by
  ext x
  simpa [Function.comp_def] using Set.ext_iff.mp (square_escape_zero_fibre A hA) x

theorem map_escapeBaseMap_squareSignReference_zero_fibre (A : ℝ) (hA : A ≠ 0) :
    Measure.map (escapeBaseMap A) r7TaggedSquareSignReference
      (Set.univ ×ˢ ({0} : Set ℝ)) = 0 := by
  unfold r7TaggedSquareSignReference
  rw [Measure.map_map (measurable_escapeBaseMap A) measurable_squareSignMap]
  rw [Measure.map_apply ((measurable_escapeBaseMap A).comp measurable_squareSignMap)
    (MeasurableSet.univ.prod (measurableSet_singleton _))]
  rw [squareSign_escape_zero_fibre A hA]
  exact measure_singleton 0

end
end VPSP.R7EscapeBranchJacobian20260924

#print axioms VPSP.R7EscapeBranchJacobian20260924.escapeScalar_unescape
#print axioms VPSP.R7EscapeBranchJacobian20260924.unescapeScalar_escape
#print axioms VPSP.R7EscapeBranchJacobian20260924.hasDerivAt_escapeScalar
#print axioms VPSP.R7EscapeBranchJacobian20260924.hasDerivAt_unescapeScalar
#print axioms VPSP.R7EscapeBranchJacobian20260924.map_escapeBaseMap_squareSign_source_Icc
#print axioms VPSP.R7EscapeBranchJacobian20260924.map_escapeBaseMap_squareSign_sourceNeg_Icc
#print axioms VPSP.R7EscapeBranchJacobian20260924.square_escape_zero_fibre
#print axioms VPSP.R7EscapeBranchJacobian20260924.map_escapeBaseMap_squareSignReference_zero_fibre
