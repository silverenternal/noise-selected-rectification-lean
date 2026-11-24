import Mathlib.MeasureTheory.Integral.Prod

namespace VPSP.P2RectangleCoefficientFubini

open MeasureTheory Set

variable {A T : Type*} [MeasurableSpace A] [MeasurableSpace T]
  (mu : Measure A) (nu : Measure T) [SFinite mu] [SFinite nu]

/-- Integrate the complete normal variable first, preserving the same tangent
indicator and the live scalar coefficient. Integrability is discharged by
the actual full-rectangle DCT before this Fubini identity is used. -/
theorem integral_tangent_indicator_eq_iterated
    (K : Set T) (hK : MeasurableSet K) (H : T → ℝ) (G : A × T → ℝ)
    (hF : Integrable (fun p : A × T => K.indicator (fun t => H t * G (p.1, t)) p.2)
      (mu.prod nu)) :
    (∫ p : A × T, K.indicator (fun t => H t * G (p.1, t)) p.2 ∂(mu.prod nu)) =
      ∫ t in K, H t * (∫ a, G (a, t) ∂mu) ∂nu := by
  rw [integral_prod_symm _ hF, ← integral_indicator hK]
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases ht : t ∈ K
  · simp only [indicator_of_mem ht, integral_const_mul]
  · simp only [indicator_of_notMem ht, integral_zero]

end VPSP.P2RectangleCoefficientFubini

#print axioms VPSP.P2RectangleCoefficientFubini.integral_tangent_indicator_eq_iterated
