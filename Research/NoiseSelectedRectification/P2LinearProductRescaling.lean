import Research.NoiseSelectedRectification.P2NormalOnlyAffineRescaling
import Mathlib.MeasureTheory.Measure.Haar.Unique

namespace VPSP.P2LinearProductRescaling

open MeasureTheory Set
open VPSP.P2NormalOnlyAffineRescaling

noncomputable section

variable {E A T : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [MeasurableSpace T] [BorelSpace T]

def linearProductHaarFactor (e : E ≃L[ℝ] A × T) : NNReal :=
  ((volume : Measure E).map e).addHaarScalarFactor ((volume : Measure A).prod (volume : Measure T))

theorem linearProductHaarFactor_pos (e : E ≃L[ℝ] A × T) :
    0 < linearProductHaarFactor e :=
  Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _

theorem map_linearProduct_eq (e : E ≃L[ℝ] A × T) :
    (volume : Measure E).map e =
      linearProductHaarFactor e • ((volume : Measure A).prod (volume : Measure T)) :=
  Measure.isAddLeftInvariant_eq_smul _ _

/-- The fixed linear Haar factor is derived from the actual e. -/
theorem setIntegral_preimage_linearProduct (e : E ≃L[ℝ] A × T)
    (C : Set (A × T)) (f : A × T → ℝ) :
    (∫ w in e ⁻¹' C, f (e w)) =
      (linearProductHaarFactor e : ℝ) * ∫ p in C, f p ∂((volume : Measure A).prod volume) := by
  have h := e.toHomeomorph.measurableEmbedding.setIntegral_map
    (μ := (volume : Measure E)) f C
  change (∫ p in C, f p ∂Measure.map e (volume : Measure E)) =
    ∫ w in e ⁻¹' C, f (e w) at h
  rw [map_linearProduct_eq e, Measure.restrict_smul, integral_smul_nnreal_measure] at h
  exact h.symm

/-- Exact affine normal rescaling of the same actual linear preimage cell. -/
theorem setIntegral_preimage_div_noise_pow_eq_indicator
    (e : E ≃L[ℝ] A × T) (a0 : A) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (C : Set (A × T)) (hC : MeasurableSet C) (f : A × T → ℝ) :
    (∫ w in e ⁻¹' C, f (e w)) / epsilon ^ Module.finrank ℝ A =
      (linearProductHaarFactor e : ℝ) *
        ∫ p, (normalAffine a0 epsilon ⁻¹' C).indicator
          (fun p => f (normalAffine a0 epsilon p)) p ∂((volume : Measure A).prod volume) := by
  rw [setIntegral_preimage_linearProduct e C f, mul_div_assoc,
    setIntegral_div_noise_pow_eq_indicator volume a0 hepsilon C hC f]

end
end VPSP.P2LinearProductRescaling

#print axioms VPSP.P2LinearProductRescaling.linearProductHaarFactor_pos
#print axioms VPSP.P2LinearProductRescaling.map_linearProduct_eq
#print axioms VPSP.P2LinearProductRescaling.setIntegral_preimage_div_noise_pow_eq_indicator
