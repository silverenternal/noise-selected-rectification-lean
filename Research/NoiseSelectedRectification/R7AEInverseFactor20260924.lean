import Research.NoiseSelectedRectification.R7EscapeWeightedBaseTransport20260924

/-!
# R7 a.e. inverse factorization on the positive escape carrier

The escape coordinate has an explicit inverse once the positive carrier is
fixed.  This module packages the only remaining exceptional source fibre:
`squareSignMap 0`.  It supplies an `AEFactorsThroughEscape` certificate for
*any measurable* square/sign density, and applies it to the literal D and Q tagged-reference normal marginals.
It does not yet identify a physical selected candidate with Q after escape.
-/
namespace VPSP.R7AEInverseFactor20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.R7ConventionalEscapeCoordinateReference20260924
open VPSP.R7EscapeNormalMarginalFubini20260924
open VPSP.R7EscapeBranchJacobian20260924
open VPSP.R7GlobalLogEscapeCOV20260924
open VPSP.R7EscapeWeightedBaseTransport20260924
open VPSP.R7TaggedTargetCommonReference20260923
open VPSP.R7SelectedRootTaggedCandidateDensity20260923
open VPSP.R7FullPosteriorCoordinateBridge20260923
open VPSP.R7FiniteTaggedSquareMap20260923
open VPSP.R7TaggedTargetCommonReference20260923 VPSP.R7SelectedRootTaggedHeadPreimage20260923
open VPSP.R7FinitePositiveBranchMap20260923
noncomputable section

/-- A representative tagged square/sign point for a positive escape point.
Outside the positive carrier this is deliberately harmless; densities below
are set to zero there. -/
def escapeBaseInverse (A : ℝ) : EscapeSign × ℝ → ℝ × ℝ :=
  fun z => (unescapeScalar A z.2, if z.1 then 1 else -1)

lemma measurable_escapeBaseInverse (A : ℝ) : Measurable (escapeBaseInverse A) := by
  unfold escapeBaseInverse unescapeScalar
  apply Measurable.prodMk
  · exact (Real.measurable_exp.comp (measurable_const.mul measurable_snd)).sub measurable_const
  · exact Measurable.ite ((measurableSet_eq : MeasurableSet ({true} : Set EscapeSign)).preimage measurable_fst) measurable_const measurable_const

/-- On the strictly positive square/sign image, the explicit escape inverse
recovers the literal tagged coordinate. -/
lemma escapeBaseInverse_escapeBaseMap_squareSign (A : ℝ) (hA : A ≠ 0) {x : ℝ}
    (hx : x ≠ 0) :
    escapeBaseInverse A (escapeBaseMap A (squareSignMap x)) = squareSignMap x := by
  have hs : unescapeScalar A (escapeScalar A (x ^ 2)) = x ^ 2 :=
    unescapeScalar_escape A (x ^ 2) hA (by nlinarith [sq_nonneg x])
  rcases lt_or_gt_of_ne hx with hx | hx
  · simpa [escapeBaseInverse, escapeBaseMap, squareSignMap, R7FinitePositiveBranchMap20260923.squareMap,
      discreteSign, escapeScalar, Real.sign_of_neg hx] using congrArg
        (fun t => (t, (-1 : ℝ))) hs
  · simpa [escapeBaseInverse, escapeBaseMap, squareSignMap, R7FinitePositiveBranchMap20260923.squareMap,
      discreteSign, escapeScalar, Real.sign_of_pos hx] using congrArg
        (fun t => (t, (1 : ℝ))) hs

/-- On the actual tagged reference, the explicit inverse recovers the source
and every mapped point lies in the strict positive escape carrier, outside
only the zero square fibre. -/
theorem ae_escapeBaseInverse_and_positive (A : ℝ) (hA : 0 < A) :
    ∀ᵐ b ∂r7TaggedSquareSignReference,
      escapeBaseInverse A (escapeBaseMap A b) = b ∧
        (escapeBaseMap A b).2 ∈ Ioi (0 : ℝ) := by
  unfold r7TaggedSquareSignReference
  have heq : MeasurableSet {b : ℝ × ℝ |
      escapeBaseInverse A (escapeBaseMap A b) = b} :=
    measurableSet_eq_fun
      ((measurable_escapeBaseInverse A).comp (measurable_escapeBaseMap A)) measurable_id
  have hpos : MeasurableSet {b : ℝ × ℝ | (escapeBaseMap A b).2 ∈ Ioi (0 : ℝ)} :=
    measurableSet_Ioi.preimage (measurable_snd.comp (measurable_escapeBaseMap A))
  change ∀ᵐ b ∂Measure.map squareSignMap volume, b ∈ {b | escapeBaseInverse A (escapeBaseMap A b) = b} ∩ {b | (escapeBaseMap A b).2 ∈ Ioi (0 : ℝ)}
  apply (ae_map_iff measurable_squareSignMap.aemeasurable (heq.inter hpos)).2
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simpa using (Real.volume_singleton (a := (0 : ℝ)))
  filter_upwards [hne] with x hx
  constructor
  · simpa using escapeBaseInverse_escapeBaseMap_squareSign A (ne_of_gt hA) hx
  · change 0 < escapeScalar A (x ^ 2)
    exact escapeScalar_pos hA (sq_pos_of_ne_zero hx)

/-- The tagged square/sign reference sees the inverse law outside only the
literal source singleton zero. -/
theorem ae_escapeBaseInverse_escapeBaseMap (A : ℝ) (hA : 0 < A) :
    escapeBaseInverse A ∘ escapeBaseMap A =ᵐ[r7TaggedSquareSignReference] id := by
  filter_upwards [ae_escapeBaseInverse_and_positive A hA] with b hb
  simpa [Function.comp_apply] using hb.1

/-- Pull a measurable square/sign density back from the explicitly selected
positive-carrier inverse.  The zero value off-carrier makes it globally
measurable while preserving its values on every escape point actually seen
by the reference. -/
def escapeInverseDensity (A : ℝ) (w : (ℝ × ℝ) → ENNReal) : EscapeSign × ℝ → ENNReal :=
  fun z => if z.2 ∈ Ioi (0 : ℝ) then w (escapeBaseInverse A z) else 0

lemma measurable_escapeInverseDensity (A : ℝ) {w : (ℝ × ℝ) → ENNReal}
    (hw : Measurable w) : Measurable (escapeInverseDensity A w) := by
  unfold escapeInverseDensity
  exact Measurable.ite (measurableSet_Ioi.preimage measurable_snd)
    (hw.comp (measurable_escapeBaseInverse A)) measurable_const

/-- Every measurable source density has an a.e. factorization through escape
coordinates.  The proof uses only the null source point `x=0`; no assertion
about the actual normal marginal `taggedNormalMarginal (D L beta)` is made. -/
noncomputable def aeFactorsThroughEscape_of_measurable
    (A : ℝ) (hA : 0 < A) (w : (ℝ × ℝ) → ENNReal) (hw : Measurable w) :
    AEFactorsThroughEscape A w := by
  refine ⟨escapeInverseDensity A w, measurable_escapeInverseDensity A hw, ?_⟩
  filter_upwards [ae_escapeBaseInverse_and_positive A hA] with b hb
  simp only [Function.comp_apply, escapeInverseDensity, if_pos hb.2]
  rw [hb.1]

/-- Fubini marginalization preserves measurability of a tagged density. -/
lemma measurable_taggedNormalMarginal
    (ρ : ((ℝ × ℝ) × ℝ) → ENNReal) (hρ : Measurable ρ) :
    Measurable (taggedNormalMarginal ρ) := by
  unfold taggedNormalMarginal
  exact hρ.lintegral_prod_right'

/-- The selected-head tagged density is measurable, so its normal marginal
can use the same inverse-coordinate transport. -/
lemma measurable_Q (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    Measurable (Q L beta T n) := by
  unfold Q
  exact ((measD L beta).indicator (measurableSet_r7TaggedSelectedRootHead T n)).const_smul _

/-- Applying the generic inverse-factor theorem to the literal measurable D
normal marginal gives its exact escape-coordinate reference density. This is
a coordinate representation only; comparison with Q is a separate step. -/
theorem escapeProjected_normalizedFullTagged_eq_escapeInverseDensity
    (L beta A : ℝ) (hA : 0 < A) :
    escapeProjected A (r7NormalizedFullTaggedTargetMeasure L beta) =
      (escapePositiveReference.withDensity (escapeSquareLogDensity A)).withDensity
        (escapeInverseDensity A (taggedNormalMarginal (D L beta))) := by
  rw [escapeProjected_normalizedFullTagged_eq_map_D_normalMarginal]
  exact map_escapeBase_withDensity_of_aeFactorsThrough A hA _
    (aeFactorsThroughEscape_of_measurable A hA _
      (measurable_taggedNormalMarginal _ (measD L beta)))

/-- The same coordinate representation for the literal selected-head Q
reference density. It does not identify a physical selected candidate until
its positive-head premise is separately supplied. -/
theorem escapeProjected_Q_eq_escapeInverseDensity
    (L beta A : ℝ) (T : ℕ → ℝ) (n : ℕ) (hA : 0 < A) :
    escapeProjected A (r7TaggedTargetReference.withDensity (Q L beta T n)) =
      (escapePositiveReference.withDensity (escapeSquareLogDensity A)).withDensity
        (escapeInverseDensity A (taggedNormalMarginal (Q L beta T n))) := by
  rw [escapeProjected_taggedReference_withDensity_eq_map_normalMarginal A (Q L beta T n)
    (measurable_Q L beta T n)]
  exact map_escapeBase_withDensity_of_aeFactorsThrough A hA _
    (aeFactorsThroughEscape_of_measurable A hA _
      (measurable_taggedNormalMarginal _ (measurable_Q L beta T n)))

/-- This closes the R7 base-reference pushforward for every measurable
square/sign density. Consumers must still separately prove that their
particular density is measurable. -/
theorem map_escapeBase_withDensity_of_measurable
    (A : ℝ) (hA : 0 < A) (w : (ℝ × ℝ) → ENNReal) (hw : Measurable w) :
    Measure.map (escapeBaseMap A) (r7TaggedSquareSignReference.withDensity w) =
      (escapePositiveReference.withDensity (escapeSquareLogDensity A)).withDensity
        (escapeInverseDensity A w) := by
  have h := map_escapeBase_withDensity_of_aeFactorsThrough A hA w
    (aeFactorsThroughEscape_of_measurable A hA w hw)
  exact h

end
end VPSP.R7AEInverseFactor20260924

#print axioms VPSP.R7AEInverseFactor20260924.measurable_escapeBaseInverse
#print axioms VPSP.R7AEInverseFactor20260924.escapeBaseInverse_escapeBaseMap_squareSign
#print axioms VPSP.R7AEInverseFactor20260924.ae_escapeBaseInverse_and_positive
#print axioms VPSP.R7AEInverseFactor20260924.map_escapeBase_withDensity_of_measurable
#print axioms VPSP.R7AEInverseFactor20260924.escapeProjected_normalizedFullTagged_eq_escapeInverseDensity
#print axioms VPSP.R7AEInverseFactor20260924.escapeProjected_Q_eq_escapeInverseDensity
