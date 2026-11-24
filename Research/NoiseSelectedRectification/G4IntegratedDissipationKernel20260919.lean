import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Integrated dissipation kernel certificate

A reusable weak-dissipation atom: an integrable nonnegative squared operator
norm with zero integral vanishes almost everywhere.  This is the measure
level step needed after an energy identity has been integrated in time.
The operator and the state curve remain abstract; no NSR-S source or PDE
identification is asserted.
-/

namespace VPSP.G4IntegratedDissipationKernel20260919

open MeasureTheory

variable {α E : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Zero integrated squared dissipation forces the operator value to vanish
almost everywhere along the state curve. -/
theorem operator_eq_zero_ae_of_integral_sq_norm_eq_zero
    (A : E →L[ℝ] E) (u : α → E) (μ : Measure α)
    (hint : Integrable (fun t => ‖A (u t)‖ ^ 2) μ)
    (hzero : ∫ t, ‖A (u t)‖ ^ 2 ∂μ = 0) :
    A ∘ u =ᵐ[μ] 0 := by
  have hnonneg : 0 ≤ᵐ[μ] (fun t => ‖A (u t)‖ ^ 2) :=
    Filter.Eventually.of_forall (fun t => sq_nonneg ‖A (u t)‖)
  have hsq : (fun t => ‖A (u t)‖ ^ 2) =ᵐ[μ] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hzero
  filter_upwards [hsq] with t ht
  have hnormsq : ‖A (u t)‖ ^ 2 = 0 := by simpa using ht
  have hnorm : ‖A (u t)‖ = 0 := sq_eq_zero_iff.mp hnormsq
  exact norm_eq_zero.mp hnorm

/-- The same certificate with an explicit integrated dissipation identity. -/
theorem operator_eq_zero_ae_of_integrated_dissipation_identity
    (A : E →L[ℝ] E) (u : α → E) (μ : Measure α)
    {energyDrop : ℝ}
    (hint : Integrable (fun t => ‖A (u t)‖ ^ 2) μ)
    (hidentity : energyDrop = 2 * ∫ t, ‖A (u t)‖ ^ 2 ∂μ)
    (hstationary : energyDrop = 0) :
    A ∘ u =ᵐ[μ] 0 := by
  apply operator_eq_zero_ae_of_integral_sq_norm_eq_zero A u μ hint
  nlinarith [hidentity, hstationary]

#print axioms operator_eq_zero_ae_of_integral_sq_norm_eq_zero
#print axioms operator_eq_zero_ae_of_integrated_dissipation_identity

end VPSP.G4IntegratedDissipationKernel20260919
