import Research.NoiseSelectedRectification.P3FiniteNoiseEnergyDomination
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! Actual normalized energy laws form a weakly continuous time curve at fixed
noise. Only positive noise has the physical likelihood interpretation; at zero
Lean's totalized division gives the prior, not a small-noise limit. This
supplies no uniform-in-noise estimate or limiting PDE. -/

namespace VPSP.P3FiniteNoiseProbabilityCurve

open Filter Topology MeasureTheory Set
open VPSP.P3FiniteNoiseCenteredSource
open VPSP.P3FiniteNoiseEnergyDomination

noncomputable section

variable {X : Type*} [MeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]
variable (E : ℝ → X → ℝ) (hEm : ∀ t, Measurable (E t))
variable (hEn : ∀ t x, 0 ≤ E t x)

def normalizedWeight (ε t : ℝ) (x : X) : ℝ :=
  timeEnergyLikelihood E ε t x / ∫ z, timeEnergyLikelihood E ε t z ∂μ

include hEm in
theorem measurable_likelihood (ε t : ℝ) :
    Measurable (timeEnergyLikelihood E ε t) :=
  Real.measurable_exp.comp ((hEm t).neg.div_const _)

include hEm hEn in
theorem evidence_pos (ε t : ℝ) :
    0 < ∫ z, timeEnergyLikelihood E ε t z ∂μ :=
  (integrable_and_integral_pos_timeEnergyLikelihood μ
    (hEm t).aestronglyMeasurable (Eventually.of_forall (hEn t))).2

include hEm hEn in
theorem normalizedWeight_nonneg (ε t : ℝ) (x : X) :
    0 ≤ normalizedWeight μ E ε t x :=
  div_nonneg (Real.exp_pos _).le (evidence_pos μ E hEm hEn ε t).le

include hEm hEn in
theorem normalizedWeight_integrable (ε t : ℝ) :
    Integrable (normalizedWeight μ E ε t) μ :=
  (integrable_and_integral_pos_timeEnergyLikelihood μ
    (hEm t).aestronglyMeasurable (Eventually.of_forall (hEn t))).1.div_const _

include hEm hEn in
theorem normalizedWeight_integral (ε t : ℝ) :
    (∫ x, normalizedWeight μ E ε t x ∂μ) = 1 := by
  simp only [normalizedWeight, integral_div]
  exact div_self (evidence_pos μ E hEm hEn ε t).ne'

/-- A genuine normalized probability measure, without a supplied probability
certificate or postulated observable limits. -/
def energyProbabilityLaw (ε t : ℝ) : ProbabilityMeasure X :=
  ⟨μ.withDensity (fun x => ENNReal.ofReal (normalizedWeight μ E ε t x)), by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (normalizedWeight_integrable μ E hEm hEn ε t)
        (Eventually.of_forall (normalizedWeight_nonneg μ E hEm hEn ε t)),
      normalizedWeight_integral μ E hEm hEn ε t]
    norm_num⟩

/-- Identity for Lean's total Bochner integral; expectation applications below
use bounded continuous tests, which are integrable under the probability law. -/
theorem integral_energyProbabilityLaw (ε t : ℝ) (φ : X → ℝ) :
    (∫ x, φ x ∂(energyProbabilityLaw μ E hEm hEn ε t : Measure X)) =
      (∫ x, φ x * timeEnergyLikelihood E ε t x ∂μ) /
        (∫ x, timeEnergyLikelihood E ε t x ∂μ) := by
  change (∫ x, φ x ∂μ.withDensity
    (fun x => ENNReal.ofReal (normalizedWeight μ E ε t x))) = _
  have hweight : Measurable (fun x => ENNReal.ofReal (normalizedWeight μ E ε t x)) :=
    ((measurable_likelihood E hEm ε t).div_const _).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul
    hweight
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have htoReal (x : X) : (ENNReal.ofReal (normalizedWeight μ E ε t x)).toReal =
      normalizedWeight μ E ε t x :=
    ENNReal.toReal_ofReal (normalizedWeight_nonneg μ E hEm hEn ε t x)
  simp_rw [htoReal, smul_eq_mul, normalizedWeight, div_mul_eq_mul_div, mul_comm]
  rw [integral_div]

/-- Pointwise time continuity of nonnegative measurable energy yields a
continuous curve of actual probability laws. The noise scale is fixed. -/
theorem continuous_energyProbabilityLaw
    [TopologicalSpace X] [BorelSpace X]
    (hEt : ∀ x, Continuous (fun t => E t x)) (ε : ℝ) :
    Continuous (energyProbabilityLaw μ E hEm hEn ε) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro φ
  simp_rw [integral_energyProbabilityLaw]
  have hW (x : X) : Continuous (fun t => timeEnergyLikelihood E ε t x) :=
    Real.continuous_exp.comp ((hEt x).neg.div_const _)
  have hden : Continuous (fun t => ∫ x, timeEnergyLikelihood E ε t x ∂μ) := by
    apply continuous_of_dominated
      (fun t => (measurable_likelihood E hEm ε t).aestronglyMeasurable)
      (bound := fun _ => (1 : ℝ))
    · intro t
      exact Eventually.of_forall (fun x => norm_timeEnergyLikelihood_le_one (hEn t x))
    · exact integrable_const _
    · exact Eventually.of_forall hW
  have hnum : Continuous (fun t => ∫ x, φ x * timeEnergyLikelihood E ε t x ∂μ) := by
    apply continuous_of_dominated
      (fun t => φ.continuous.measurable.aestronglyMeasurable.mul
        (measurable_likelihood E hEm ε t).aestronglyMeasurable)
      (bound := fun _ => ‖φ‖)
    · intro t
      apply Eventually.of_forall
      intro x
      simp only [Pi.mul_apply]
      rw [norm_mul]
      calc
        ‖φ x‖ * ‖timeEnergyLikelihood E ε t x‖ ≤ ‖φ x‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_timeEnergyLikelihood_le_one (hEn t x))
            (norm_nonneg _)
        _ ≤ ‖φ‖ := by simpa using φ.norm_coe_le_norm x
    · exact integrable_const _
    · exact Eventually.of_forall (fun x => continuous_const.mul (hW x))
  exact hnum.div hden (fun t => (evidence_pos μ E hEm hEn ε t).ne')

/-- Residual likelihood law for a moving Euclidean forward map and target. -/
def residualProbabilityCurve {m : ℕ}
    (F : ℝ → X → EuclideanSpace ℝ (Fin m))
    (y : ℝ → EuclideanSpace ℝ (Fin m))
    (hFm : ∀ t, Measurable (F t)) (ε : ℝ) : ℝ → ProbabilityMeasure X :=
  energyProbabilityLaw μ (fun t x => ‖F t x - y t‖ ^ 2)
    (fun t => ((hFm t).sub measurable_const).norm.pow_const 2)
    (fun _ _ => sq_nonneg _) ε

/-- The finite-noise probability curve is derived from the moving forward
map, rather than supplied as an abstract family of already continuous laws. -/
theorem continuous_residualProbabilityCurve
    [TopologicalSpace X] [BorelSpace X] {m : ℕ}
    (F : ℝ → X → EuclideanSpace ℝ (Fin m))
    (y : ℝ → EuclideanSpace ℝ (Fin m))
    (hFm : ∀ t, Measurable (F t))
    (hFt : ∀ x, Continuous (fun t => F t x)) (hy : Continuous y) (ε : ℝ) :
    Continuous (residualProbabilityCurve μ F y hFm ε) := by
  apply continuous_energyProbabilityLaw
  intro x
  exact ((hFt x).sub hy).norm.pow 2

end
end VPSP.P3FiniteNoiseProbabilityCurve

#print axioms VPSP.P3FiniteNoiseProbabilityCurve.energyProbabilityLaw
#print axioms VPSP.P3FiniteNoiseProbabilityCurve.integral_energyProbabilityLaw
#print axioms VPSP.P3FiniteNoiseProbabilityCurve.continuous_energyProbabilityLaw
#print axioms VPSP.P3FiniteNoiseProbabilityCurve.continuous_residualProbabilityCurve
