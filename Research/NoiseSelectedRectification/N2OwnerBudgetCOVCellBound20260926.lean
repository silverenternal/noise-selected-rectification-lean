import Research.NoiseSelectedRectification.N2PhysicalSpecCellBoundFromOwnerFibre20260926

/-!
# N2 owner-budget/COV cell-bound consumer

This is a typed composition point for the missing physical transport: once a
Hausdorff/chart COV caller identifies an image-side lintegral with a source
cell integral and bounds its transformed integrand by the intrinsic `G_q`
majorant, the repeated-label owner budget immediately gives the owner mass
bound.  No image equality or transport is inferred here.
-/
namespace VPSP.N2OwnerBudgetCOVCellBound20260926

open Set MeasureTheory
open scoped ENNReal BigOperators
open VPSP.N2PhysicalSpecCellBoundFromOwnerFibre20260926

noncomputable section

/-- A COV identity plus source-side domination consumes the repeated-label
owner-fibre budget and yields one image-cell bound. -/
theorem image_lintegral_le_owner_of_cov_and_owner_budget
    {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Countable ι]
    {μX : Measure X} {μY : Measure Y}
    {E : ℕ → Set X} {I : ℕ → Set Y}
    {T G : ℕ → X → ℝ≥0∞} {label : ℕ → ι}
    {ownerMass : ι → ℝ≥0∞} {g : Y → ℝ≥0∞}
    (hfibre : ∀ alpha,
      (∑' b : (label ⁻¹' ({alpha} : Set ι)),
        ∫⁻ x, G b x ∂μX.restrict (E b)) ≤ ownerMass alpha)
    (hcov : ∀ n,
      (∫⁻ y, g y ∂μY.restrict (I n)) =
        ∫⁻ x, T n x ∂μX.restrict (E n))
    (hdom : ∀ n, ∀ᵐ x ∂μX.restrict (E n), T n x ≤ G n x) :
    ∀ n, (∫⁻ y, g y ∂μY.restrict (I n)) ≤ ownerMass (label n) := by
  intro n
  rw [hcov n]
  calc
    (∫⁻ x, T n x ∂μX.restrict (E n)) ≤
        ∫⁻ x, G n x ∂μX.restrict (E n) := by
      exact lintegral_mono_ae (hdom n)
    _ ≤ ∑' b : (label ⁻¹' ({label n} : Set ι)),
        ∫⁻ x, G b x ∂μX.restrict (E b) := by
      exact ENNReal.le_tsum (⟨n, by simp⟩ : (label ⁻¹' ({label n} : Set ι)))
    _ ≤ ownerMass (label n) := hfibre (label n)


/-- The normalized variant returns to the unnormalised image integral using a
finite positive ENNReal scale.  This is the exact shape needed by a physical
`Spec.cellBound` caller. -/
theorem image_lintegral_le_scaled_owner_of_normalized_cov_and_owner_budget
    {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Countable ι]
    {μX : Measure X} {μY : Measure Y}
    {E : ℕ → Set X} {I : ℕ → Set Y}
    {T G : ℕ → X → ℝ≥0∞} {label : ℕ → ι}
    {ownerMass : ι → ℝ≥0∞} {g : Y → ℝ≥0∞} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hcTop : c ≠ ∞)
    (hfibre : ∀ alpha,
      (∑' b : (label ⁻¹' ({alpha} : Set ι)),
        ∫⁻ x, G b x ∂μX.restrict (E b)) ≤ ownerMass alpha)
    (hcov : ∀ n,
      (∫⁻ y, g y / c ∂μY.restrict (I n)) =
        ∫⁻ x, T n x ∂μX.restrict (E n))
    (hdom : ∀ n, ∀ᵐ x ∂μX.restrict (E n), T n x ≤ G n x) :
    ∀ n, (∫⁻ y, g y ∂μY.restrict (I n)) ≤ c * ownerMass (label n) := by
  intro n
  have hnorm : (∫⁻ y, g y / c ∂μY.restrict (I n)) ≤ ownerMass (label n) := by
    exact image_lintegral_le_owner_of_cov_and_owner_budget hfibre hcov hdom n
  calc
    (∫⁻ y, g y ∂μY.restrict (I n)) =
        ∫⁻ y, c * (g y / c) ∂μY.restrict (I n) := by
      congr 1
      funext y
      exact (ENNReal.mul_div_cancel hc0 hcTop).symm
    _ = c * (∫⁻ y, g y / c ∂μY.restrict (I n)) := by
      rw [lintegral_const_mul' c _ hcTop]
    _ ≤ c * ownerMass (label n) := mul_le_mul_right hnorm _

end
end VPSP.N2OwnerBudgetCOVCellBound20260926

#print axioms VPSP.N2OwnerBudgetCOVCellBound20260926.image_lintegral_le_owner_of_cov_and_owner_budget
#print axioms VPSP.N2OwnerBudgetCOVCellBound20260926.image_lintegral_le_scaled_owner_of_normalized_cov_and_owner_budget
