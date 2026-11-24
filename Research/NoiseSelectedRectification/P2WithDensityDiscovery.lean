import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
namespace VPSP.P2WithDensityDiscovery
open MeasureTheory Set
open scoped ENNReal
noncomputable section

/-- Exact density-to-set-integral rewrite for measurable B. -/
theorem withDensity_restrict_eval
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {S B : Set X}
    (hB : MeasurableSet B) (hBS : B ⊆ S) (J : X → ℝ) :
    (μ.restrict S).withDensity (fun x => ENNReal.ofReal (J x)) B =
      ∫⁻ x in B, ENNReal.ofReal (J x) ∂μ := by
  rw [MeasureTheory.withDensity_apply _ hB]
  change (∫⁻ x, ENNReal.ofReal (J x) ∂((μ.restrict S).restrict B)) = _
  rw [Measure.restrict_restrict hB]
  rw [show B ∩ S = B from inter_eq_left.mpr hBS]

/-- If the density is supported by S, the ambient and restricted set
integrals agree on B⊆S. -/
theorem restricted_lintegral_ofReal_eval
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {S B : Set X}
    (hB : MeasurableSet B) (hBS : B ⊆ S) (J : X → ℝ) :
    ∫⁻ x in B, ENNReal.ofReal (J x) ∂(μ.restrict S) =
      ∫⁻ x in B, ENNReal.ofReal (J x) ∂μ := by
  change (∫⁻ x, ENNReal.ofReal (J x) ∂((μ.restrict S).restrict B)) = _
  rw [Measure.restrict_restrict hB]
  rw [show B ∩ S = B from inter_eq_left.mpr hBS]

end
end VPSP.P2WithDensityDiscovery
#print axioms VPSP.P2WithDensityDiscovery.withDensity_restrict_eval
#print axioms VPSP.P2WithDensityDiscovery.restricted_lintegral_ofReal_eval
