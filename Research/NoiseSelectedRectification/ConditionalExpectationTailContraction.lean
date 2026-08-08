import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Conditional-expectation tail contraction

This file isolates the probability-theoretic law atom used by LC3.  If a
displacement is decomposed as `D = Dcore + Dtail`, conditional expectation
preserves the sum, while the tail cannot grow in `L²` after conditioning.

These statements are deliberately limited.  They control an equivalence
class of random variables in `L²`; they do not provide a spatial derivative
of a chosen conditional-expectation representative, an ODE uniqueness
theorem, or a regular-Lagrangian-flow estimate.  Such conclusions require
independent Sobolev, one-sided-Lipschitz, or RLF hypotheses.
-/

open scoped ENNReal MeasureTheory

namespace VPSP.ConditionalExpectationTailContraction

open MeasureTheory

variable {Ω E : Type*} [NormedAddCommGroup E]
variable {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}

section BanachValued

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- Conditional expectation respects a specified core--tail decomposition.
The equality is necessarily almost everywhere because `condExp` is a
representative of an equivalence class. -/
theorem condExp_eq_core_add_tail_ae
    [IsProbabilityMeasure μ]
    {D Dcore Dtail : Ω → E}
    (hcore : Integrable Dcore μ) (htail : Integrable Dtail μ)
    (hD : D =ᵐ[μ] Dcore + Dtail) :
    μ[D | m] =ᵐ[μ] μ[Dcore | m] + μ[Dtail | m] := by
  exact (condExp_congr_ae hD).trans (condExp_add hcore htail m)

/-- The pointwise conditional Jensen bound behind the `L²` contraction.
It is stated separately to expose exactly what is, and is not, controlled. -/
theorem norm_condExp_tail_le_condExp_norm_ae
    [IsProbabilityMeasure μ] (Dtail : Ω → E) :
    (fun ω => ‖μ[Dtail | m] ω‖) ≤ᵐ[μ] μ[(fun ω => ‖Dtail ω‖) | m] := by
  exact norm_condExp_le Dtail

/-- Raw-function formulation of the LC3 tail estimate.  `lpNorm` is the
ordinary real `L²` norm, and the conclusion is valid for Banach-valued tails. -/
theorem condExp_tail_lpNorm_two_le
    [IsProbabilityMeasure μ]
    (Dtail : Ω → E) (htail : MemLp Dtail (2 : ℝ≥0∞) μ) :
    lpNorm μ[Dtail | m] (2 : ℝ≥0∞) μ ≤ lpNorm Dtail (2 : ℝ≥0∞) μ := by
  exact htail.lpNorm_condExp_le_lpNorm (by norm_num)

end BanachValued

section HilbertL2

variable [InnerProductSpace ℝ E] [CompleteSpace E]

/-- At the quotient-space level, the conditional expectation is literally a
linear orthogonal projection, hence preserves the core--tail sum exactly. -/
theorem condExpL2_core_tail_add
    [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) (Dcore Dtail : Lp E (2 : ℝ≥0∞) μ) :
    condExpL2 E ℝ hm (Dcore + Dtail) =
      condExpL2 E ℝ hm Dcore + condExpL2 E ℝ hm Dtail := by
  exact map_add (condExpL2 E ℝ hm) Dcore Dtail

/-- Exact `L²`-space version of the LC3 contraction
`‖E[Dtail | m]‖₂ ≤ ‖Dtail‖₂`. -/
theorem norm_condExpL2_tail_le
    [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) (Dtail : Lp E (2 : ℝ≥0∞) μ) :
    ‖(condExpL2 E ℝ hm Dtail : Lp E (2 : ℝ≥0∞) μ)‖ ≤ ‖Dtail‖ := by
  exact norm_condExpL2_coe_le hm Dtail

/-- A bundled law atom: exact linear splitting plus tail contraction.  No
regularity or uniqueness claim is included in the result type. -/
theorem condExpL2_split_and_tail_contract
    [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) (D Dcore Dtail : Lp E (2 : ℝ≥0∞) μ)
    (hD : D = Dcore + Dtail) :
    condExpL2 E ℝ hm D = condExpL2 E ℝ hm Dcore + condExpL2 E ℝ hm Dtail ∧
      ‖(condExpL2 E ℝ hm Dtail : Lp E (2 : ℝ≥0∞) μ)‖ ≤ ‖Dtail‖ := by
  constructor
  · rw [hD]
    exact condExpL2_core_tail_add hm Dcore Dtail
  · exact norm_condExpL2_tail_le hm Dtail

end HilbertL2

/-! ## Representative counterexample gate

The next two atoms explain why an `L²` statement cannot be read as a
pointwise ODE statement.  A one-point spike is the zero `L²(volume)` class,
but it changes the pointwise vector-field value at the constant trajectory.
-/

noncomputable def pointSpike (x : ℝ) : ℝ := if x = 0 then 1 else 0

theorem pointSpike_ae_eq_zero_of_singleton_null
    (μ : Measure ℝ) (hnull : μ ({0} : Set ℝ) = 0) :
    pointSpike =ᵐ[μ] (0 : ℝ → ℝ) := by
  have hne : ∀ᵐ x : ℝ ∂μ, x ≠ 0 := by
    rw [ae_iff]
    have hset : {x : ℝ | ¬x ≠ 0} = ({0} : Set ℝ) := by
      ext x
      simp
    rw [hset]
    exact hnull
  filter_upwards [hne] with x hx
  simp [pointSpike, hx]

/-- Although `pointSpike` and zero are the same `L²` class, the constant
curve cannot have derivative `pointSpike 0`.  Pointwise ODE semantics thus
requires a selected regular representative, not just conditional `L²`
contraction. -/
theorem constant_curve_not_hasDerivAt_pointSpike_zero :
    ¬ HasDerivAt (fun _ : ℝ => (0 : ℝ)) (pointSpike 0) 0 := by
  intro hspike
  have hzero : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const 0 0
  have hunique := hspike.unique hzero
  norm_num [pointSpike] at hunique

end VPSP.ConditionalExpectationTailContraction

#print axioms VPSP.ConditionalExpectationTailContraction.condExp_eq_core_add_tail_ae
#print axioms VPSP.ConditionalExpectationTailContraction.norm_condExp_tail_le_condExp_norm_ae
#print axioms VPSP.ConditionalExpectationTailContraction.condExp_tail_lpNorm_two_le
#print axioms VPSP.ConditionalExpectationTailContraction.condExpL2_core_tail_add
#print axioms VPSP.ConditionalExpectationTailContraction.norm_condExpL2_tail_le
#print axioms VPSP.ConditionalExpectationTailContraction.condExpL2_split_and_tail_contract
#print axioms VPSP.ConditionalExpectationTailContraction.pointSpike_ae_eq_zero_of_singleton_null
#print axioms VPSP.ConditionalExpectationTailContraction.constant_curve_not_hasDerivAt_pointSpike_zero
