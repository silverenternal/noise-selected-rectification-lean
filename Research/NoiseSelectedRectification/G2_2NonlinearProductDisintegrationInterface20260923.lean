import Research.NoiseSelectedRectification.G2_2ENNRealPullbackInterface20260921

namespace VPSP.G2_2NonlinearProductDisintegrationInterface20260923

open MeasureTheory Set
open scoped ENNReal
open VPSP.G2_2ENNRealPullbackInterface20260921

noncomputable section

/-- A global Jacobian/Radon--Nikodym pushforward certificate restricts to a
product-coordinate subcell when that subcell is literally a preimage. -/
theorem map_restrict_withDensity_eq_product_restrict_of_global
    {X P : Type*} [MeasurableSpace X] [MeasurableSpace P]
    (μ : Measure X) (κ : Measure P) (T : X → P) (J : X → ℝ≥0∞)
    (sourceCell : Set X) (productCell : Set P)
    (hsourceCell : MeasurableSet sourceCell)
    (hproductCell : MeasurableSet productCell)
    (hT : Measurable T)
    (hglobal : Measure.map T (μ.withDensity J) = κ)
    (hcell : sourceCell = T ⁻¹' productCell) :
    Measure.map T ((μ.restrict sourceCell).withDensity J) =
      κ.restrict productCell := by
  rw [← restrict_withDensity hsourceCell J, hcell,
    ← Measure.restrict_map hT hproductCell, hglobal]

/-- The accompanying ENNReal integral formula.  The Jacobian/RN density is
kept explicitly on the source; no unweighted product-volume transport is
asserted. -/
theorem setLIntegral_product_eq_setLIntegral_weighted_source_of_global
    {X P : Type*} [MeasurableSpace X] [MeasurableSpace P]
    (μ : Measure X) (κ : Measure P) (T : X → P) (J : X → ℝ≥0∞)
    (sourceCell : Set X) (productCell : Set P) (productWeight : P → ℝ≥0∞)
    (hsourceCell : MeasurableSet sourceCell)
    (hproductCell : MeasurableSet productCell)
    (hT : Measurable T)
    (hJ : Measurable J)
    (hproductWeight : Measurable productWeight)
    (hglobal : Measure.map T (μ.withDensity J) = κ)
    (hcell : sourceCell = T ⁻¹' productCell) :
    ∫⁻ p in productCell, productWeight p ∂κ =
      ∫⁻ w in sourceCell, J w * productWeight (T w) ∂μ := by
  have hmap := map_restrict_withDensity_eq_product_restrict_of_global
    μ κ T J sourceCell productCell hsourceCell hproductCell hT hglobal hcell
  rw [← hmap, lintegral_map hproductWeight hT]
  rw [← restrict_withDensity hsourceCell J]
  simpa [Function.comp_def] using
    (setLIntegral_withDensity_eq_setLIntegral_mul μ hJ (hproductWeight.comp hT) hsourceCell)

end
end VPSP.G2_2NonlinearProductDisintegrationInterface20260923

#print axioms VPSP.G2_2NonlinearProductDisintegrationInterface20260923.map_restrict_withDensity_eq_product_restrict_of_global
#print axioms VPSP.G2_2NonlinearProductDisintegrationInterface20260923.setLIntegral_product_eq_setLIntegral_weighted_source_of_global
