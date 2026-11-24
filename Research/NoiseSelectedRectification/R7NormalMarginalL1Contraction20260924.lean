import Research.NoiseSelectedRectification.R7AEInverseFactor20260924

/-!
# Normal-marginal `L¹` contraction

Marginalising an integrable real density over a product fibre contracts the
real `L¹` distance.  This is the analytic producer needed before the R7
normal-marginal escape densities can inherit the already proved full tagged
coordinate estimate.  It is intentionally a generic product theorem: the
conversion from ENNReal R7 densities to these real integrable functions and
the subsequent escape-coordinate integral transport remain separate atoms.
-/
namespace VPSP.R7NormalMarginalL1Contraction20260924

open MeasureTheory
noncomputable section

/-- Integrate the second (normal) product coordinate out of a real density. -/
def normalMarginal {α β : Type*} [MeasurableSpace β]
    (ν : Measure β) (f : α × β → ℝ) : α → ℝ :=
  fun x => ∫ y, f (x, y) ∂ν

/-- Fibre marginalisation contracts real `L¹` distance. -/
theorem integral_norm_normalMarginal_sub_le
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f g : α × β → ℝ) (hf : Integrable f (μ.prod ν))
    (hg : Integrable g (μ.prod ν)) :
    (∫ x, ‖normalMarginal ν f x - normalMarginal ν g x‖ ∂μ) ≤
      ∫ z, ‖f z - g z‖ ∂μ.prod ν := by
  have hfib_f : ∀ᵐ x ∂μ, Integrable (fun y => f (x, y)) ν := hf.prod_right_ae
  have hfib_g : ∀ᵐ x ∂μ, Integrable (fun y => g (x, y)) ν := hg.prod_right_ae
  have hpoint : (fun x => ‖normalMarginal ν f x - normalMarginal ν g x‖) ≤ᵐ[μ]
      fun x => ∫ y, ‖f (x, y) - g (x, y)‖ ∂ν := by
    filter_upwards [hfib_f, hfib_g] with x hfx hgx
    change ‖(∫ y, f (x, y) ∂ν) - ∫ y, g (x, y) ∂ν‖ ≤ _
    rw [← integral_sub hfx hgx]
    exact norm_integral_le_integral_norm _
  have hleft : Integrable (fun x => ‖normalMarginal ν f x - normalMarginal ν g x‖) μ :=
    ((hf.integral_prod_left).sub (hg.integral_prod_left)).norm
  have hright : Integrable (fun x => ∫ y, ‖f (x, y) - g (x, y)‖ ∂ν) μ :=
    by simpa [Pi.sub_apply] using (hf.sub hg).norm.integral_norm_prod_left
  calc
    (∫ x, ‖normalMarginal ν f x - normalMarginal ν g x‖ ∂μ) ≤
        ∫ x, ∫ y, ‖f (x, y) - g (x, y)‖ ∂ν ∂μ :=
      integral_mono_ae hleft hright hpoint
    _ = ∫ z, ‖f z - g z‖ ∂μ.prod ν := by
      rw [integral_prod (fun z => ‖f z - g z‖) (hf.sub hg).norm]

end
end VPSP.R7NormalMarginalL1Contraction20260924

#print axioms VPSP.R7NormalMarginalL1Contraction20260924.integral_norm_normalMarginal_sub_le
