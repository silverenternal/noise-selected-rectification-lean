import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.MeasurableEquiv

namespace VPSP.P2NormalOnlyAffineRescaling

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {A T : Type*}
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]
  [MeasurableSpace T] (ν : Measure T) [SFinite ν]

def normalAffine (a0 : A) (epsilon : ℝ) (p : A × T) : A × T :=
  (a0 + epsilon • p.1, p.2)

def normalAffineEquiv (a0 : A) {epsilon : ℝ} (hne : epsilon ≠ 0) :
    (A × T) ≃ᵐ (A × T) :=
  ((MeasurableEquiv.smul₀ epsilon hne : A ≃ᵐ A).trans
    (MeasurableEquiv.addLeft a0)).prodCongr (MeasurableEquiv.refl T)

omit [FiniteDimensional ℝ A] in
@[simp] theorem normalAffineEquiv_apply (a0 : A) {epsilon : ℝ} (hne : epsilon ≠ 0)
    (p : A × T) : normalAffineEquiv a0 hne p = normalAffine a0 epsilon p := rfl

/-- Only the normal dimension enters the affine rescaling factor. -/
theorem map_normalAffine (a0 : A) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Measure.map (normalAffine a0 epsilon) ((volume : Measure A).prod ν) =
      ENNReal.ofReal ((epsilon ^ Module.finrank ℝ A)⁻¹) • ((volume : Measure A).prod ν) := by
  have hnormal : Measure.map (fun a : A => a0 + epsilon • a) volume =
      ENNReal.ofReal ((epsilon ^ Module.finrank ℝ A)⁻¹) • (volume : Measure A) := by
    rw [show (fun a : A => a0 + epsilon • a) = (fun a => a0 + a) ∘ (fun a => epsilon • a) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_addHaar_smul volume hepsilon.ne', Measure.map_smul,
      Measure.IsAddLeftInvariant.map_add_left_eq_self]
    rw [abs_of_pos (inv_pos.mpr (pow_pos hepsilon _))]
  change Measure.map (Prod.map (fun a : A => a0 + epsilon • a) id) _ = _
  rw [← Measure.map_prod_map volume ν (by fun_prop) measurable_id,
    hnormal, Measure.map_id, Measure.prod_smul_left]

/-- Exact normal-only integral rescaling. Measurable invertibility makes
this identity valid for the total Bochner integral; analytic applications
must establish their own integrability for limits or estimates. -/
theorem integral_comp_normalAffine (a0 : A) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (f : A × T → ℝ) :
    (∫ p, f (normalAffine a0 epsilon p) ∂((volume : Measure A).prod ν)) =
      (∫ p, f p ∂((volume : Measure A).prod ν)) / epsilon ^ Module.finrank ℝ A := by
  have h := integral_map_equiv (μ := (volume : Measure A).prod ν)
    (normalAffineEquiv a0 hepsilon.ne') f
  simp only [normalAffineEquiv_apply] at h
  have heq : (normalAffineEquiv a0 hepsilon.ne' : A × T → A × T) = normalAffine a0 epsilon := rfl
  rw [heq, map_normalAffine ν a0 hepsilon, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hepsilon.le _)), smul_eq_mul] at h
  simpa only [div_eq_mul_inv, mul_comm] using h.symm

/-- The fixed-region integral is precisely the moving preimage indicator
integral. The tangent region is unchanged by normalAffine. -/
theorem setIntegral_div_noise_pow_eq_indicator (a0 : A) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (C : Set (A × T)) (hC : MeasurableSet C)
    (f : A × T → ℝ) :
    (∫ p in C, f p ∂((volume : Measure A).prod ν)) / epsilon ^ Module.finrank ℝ A =
      ∫ p, (normalAffine a0 epsilon ⁻¹' C).indicator
        (fun p => f (normalAffine a0 epsilon p)) p ∂((volume : Measure A).prod ν) := by
  have h := integral_comp_normalAffine ν a0 hepsilon (C.indicator f)
  rw [integral_indicator hC] at h
  rw [← h]
  congr 1

end
end VPSP.P2NormalOnlyAffineRescaling

#print axioms VPSP.P2NormalOnlyAffineRescaling.map_normalAffine
#print axioms VPSP.P2NormalOnlyAffineRescaling.integral_comp_normalAffine
#print axioms VPSP.P2NormalOnlyAffineRescaling.setIntegral_div_noise_pow_eq_indicator
