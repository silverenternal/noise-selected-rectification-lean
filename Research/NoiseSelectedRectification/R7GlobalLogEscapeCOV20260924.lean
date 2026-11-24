import Research.NoiseSelectedRectification.R7EscapeBranchJacobian20260924

/-!
# R7 global positive escape-coordinate geometry

This is the global geometric part of the square/sign-to-log escape change of
variables.  For `A > 0`, `t ↦ log (1+t)/A` is an order isomorphism of the
strictly positive half-line, with explicit inverse `y ↦ exp (A*y)-1`, and the
only omitted square source fibre is the singleton `0`, already shown null for
the actual square/sign reference.

It does **not** assert a whole-half-line pushforward density formula.  In
particular the finite-window CoV results cannot be promoted just because the
positive half-line is exhausted: the relevant reference measures have
infinite total mass.  The final measure-level CoV remains an explicit
obligation below.
-/

namespace VPSP.R7GlobalLogEscapeCOV20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.R7ConventionalEscapeCoordinateReference20260924
open VPSP.R7EscapeNormalMarginalFubini20260924
open VPSP.R7EscapeBranchJacobian20260924
noncomputable section

lemma escapeScalar_pos {A t : ℝ} (hA : 0 < A) (ht : 0 < t) :
    0 < escapeScalar A t := by
  unfold escapeScalar
  exact div_pos (Real.log_pos (by linarith)) hA

lemma unescapeScalar_pos {A y : ℝ} (hA : 0 < A) (hy : 0 < y) :
    0 < unescapeScalar A y := by
  unfold unescapeScalar
  rw [sub_pos]
  exact (Real.one_lt_exp_iff).mpr (mul_pos hA hy)

lemma escapeScalar_strictMonoOn {A : ℝ} (hA : 0 < A) :
    StrictMonoOn (escapeScalar A) (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  unfold escapeScalar
  apply (div_lt_div_iff_of_pos_right hA).mpr
  exact Real.strictMonoOn_log (show 0 < 1 + x by linarith)
    (show 0 < 1 + y by linarith) (by linarith)

lemma escapeScalar_mapsTo_Ioi {A : ℝ} (hA : 0 < A) :
    MapsTo (escapeScalar A) (Ioi 0) (Ioi 0) :=
  fun _ ht => escapeScalar_pos hA ht

lemma unescapeScalar_mapsTo_Ioi {A : ℝ} (hA : 0 < A) :
    MapsTo (unescapeScalar A) (Ioi 0) (Ioi 0) :=
  fun _ hy => unescapeScalar_pos hA hy

/-- The global positive coordinate map is bijective between the two open
half-lines.  This is a set-level global statement, independent of measures. -/
theorem escapeScalar_bijOn_Ioi {A : ℝ} (hA : 0 < A) :
    Set.BijOn (escapeScalar A) (Ioi 0) (Ioi 0) := by
  refine ⟨escapeScalar_mapsTo_Ioi hA, (escapeScalar_strictMonoOn hA).injOn, ?_⟩
  intro y hy
  refine ⟨unescapeScalar A y, unescapeScalar_mapsTo_Ioi hA hy, ?_⟩
  exact escapeScalar_unescape A y (ne_of_gt hA)

/-- The absolute Jacobian of the inverse on the positive escape half-line. -/
lemma abs_deriv_unescapeScalar {A y : ℝ} (hA : 0 < A) :
    |deriv (unescapeScalar A) y| = A * Real.exp (A * y) := by
  rw [hasDerivAt_unescapeScalar A y |>.deriv]
  exact abs_of_pos (mul_pos hA (Real.exp_pos _))

/-- The branch-space reference which a genuine global CoV must identify.
The two Boolean branches both carry the same Lebesgue density. -/
noncomputable def escapePositiveReference : Measure (EscapeSign × ℝ) :=
  escapeReference.restrict ((Set.univ : Set EscapeSign) ×ˢ Ioi (0 : ℝ))

lemma measurableSet_escapePositive : MeasurableSet ((Set.univ : Set EscapeSign) ×ˢ Ioi (0 : ℝ)) :=
  (MeasurableSet.univ : MeasurableSet (Set.univ : Set EscapeSign)).prod measurableSet_Ioi

/-- Candidate branch density relative to `Bool × Lebesgue`.  On `y>0` it is
`A exp(Ay) / (2 sqrt(exp(Ay)-1))`: the reciprocal square Jacobian followed by
the inverse-log Jacobian.  Values outside the positive escape half-line are
irrelevant after restriction to `escapePositiveReference`. -/
noncomputable def escapeSquareLogDensity (A : ℝ) : EscapeSign × ℝ → ENNReal :=
  fun z => ENNReal.ofReal
    (A * Real.exp (A * z.2) / (2 * Real.sqrt (Real.exp (A * z.2) - 1)))

lemma measurable_escapeSquareLogDensity (A : ℝ) :
    Measurable (escapeSquareLogDensity A) := by
  unfold escapeSquareLogDensity
  exact (((measurable_const.mul
    (Real.measurable_exp.comp (measurable_const.mul measurable_snd))).div
    (measurable_const.mul
      (measurable_id.sqrt.comp
        ((Real.measurable_exp.comp (measurable_const.mul measurable_snd)).sub measurable_const)))).ennreal_ofReal)

/-- Exact target of the still-open whole-half-line change-of-variables step.
This is a certificate type, not an inhabitant: the existing finite-window
transport does not construct it.  Requiring the literal equality prevents a
later consumer from confusing the candidate formula with an established
pushforward result. -/
structure GlobalEscapeBaseCOV (A : ℝ) where
  hA : 0 < A
  pushforward_eq :
    Measure.map (escapeBaseMap A) r7TaggedSquareSignReference =
      escapePositiveReference.withDensity (escapeSquareLogDensity A)

/-- A checked certificate gives precisely the intended `Bool × Lebesgue`
with-density representation.  No certificate is produced in this module. -/
theorem GlobalEscapeBaseCOV.as_escapeReference_formula {A : ℝ}
    (h : GlobalEscapeBaseCOV A) :
    Measure.map (escapeBaseMap A) r7TaggedSquareSignReference =
      escapePositiveReference.withDensity (escapeSquareLogDensity A) :=
  h.pushforward_eq

/-- The actual square/sign reference assigns zero mass to the omitted zero
escape fibre.  Thus a future global half-line COV only has to account for the
strict-positive branches, with no hidden atom at escape zero. -/
theorem actual_squareSign_escape_zero_fibre_null {A : ℝ} (hA : 0 < A) :
    Measure.map (escapeBaseMap A) r7TaggedSquareSignReference
      (Set.univ ×ˢ ({0} : Set ℝ)) = 0 :=
  map_escapeBaseMap_squareSignReference_zero_fibre A (ne_of_gt hA)

end
end VPSP.R7GlobalLogEscapeCOV20260924

#print axioms VPSP.R7GlobalLogEscapeCOV20260924.escapeScalar_bijOn_Ioi
#print axioms VPSP.R7GlobalLogEscapeCOV20260924.abs_deriv_unescapeScalar
#print axioms VPSP.R7GlobalLogEscapeCOV20260924.GlobalEscapeBaseCOV.as_escapeReference_formula
#print axioms VPSP.R7GlobalLogEscapeCOV20260924.actual_squareSign_escape_zero_fibre_null
