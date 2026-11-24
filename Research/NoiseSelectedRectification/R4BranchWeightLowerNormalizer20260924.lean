import Mathlib
import Research.NoiseSelectedRectification.R4AllSeparationUniformRatio20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedNearestContactWeightAtom

/-!
# R4 branch-weight lower normalizer middleware

This module turns an explicitly supplied pointwise branch-weight floor and
integrability of its literal weighted kernel into a lower normalizer bound.
It is deliberately conditional: it does not construct `q*h` integrability
and does not prove display (14), a normalized law, or a TV bound.
-/

namespace VPSP.R4BranchWeightLowerNormalizer20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4AllSeparationUniformRatio20260924
open VPSP.R4BranchAdaptedTwoRootHLowerBoundAtom20260924
open VPSP.R4BranchAdaptedNearestContactWeightAtom

/-- A pointwise nonnegative floor for an integrable branch weight gives the
corresponding lower bound for the literal algebraic-kernel normalizer. -/
theorem c_mul_H_le_integral_branchWeight_mul_h
    {m n : ℕ} {L c : ℝ} {q : ℝ → ℝ}
    (hm : 0 < m) (hn : 0 < n) (hc : 0 ≤ c)
    (hq : Integrable (fun y : ℝ => q y * h m n L y) volume)
    (hfloor : ∀ y : ℝ, c ≤ q y) :
    c * H m n L ≤ ∫ y : ℝ, q y * h m n L y := by
  have hconstant : Integrable (fun y : ℝ => c * h m n L y) volume :=
    (R4BranchAdaptedAlgebraicKernelIntegrability20260924.integrable_h hm hn L).const_mul c
  have hq_nonneg : ∀ y : ℝ, 0 ≤ q y := fun y => le_trans hc (hfloor y)
  have hpoint : ∀ y : ℝ, c * h m n L y ≤ q y * h m n L y := by
    intro y
    exact mul_le_mul (hfloor y) le_rfl (h_nonneg m n L y) (hq_nonneg y)
  calc
    c * H m n L = ∫ y : ℝ, c * h m n L y := by
      simp only [H, integral_const_mul]
    _ ≤ ∫ y : ℝ, q y * h m n L y := integral_mono hconstant hq hpoint

/-- If the common branch-weight floor is strictly positive, the literal
weighted normalizer is strictly positive. -/
theorem integral_branchWeight_mul_h_pos
    {m n : ℕ} {L c : ℝ} {q : ℝ → ℝ}
    (hm : 0 < m) (hn : 0 < n) (hc : 0 < c)
    (hq : Integrable (fun y : ℝ => q y * h m n L y) volume)
    (hfloor : ∀ y : ℝ, c ≤ q y) :
    0 < ∫ y : ℝ, q y * h m n L y := by
  have hlower := c_mul_H_le_integral_branchWeight_mul_h hm hn hc.le hq hfloor
  exact (mul_pos hc (H_pos_allSeparation hm hn)).trans_le hlower

/-- The exact nearest-contact branch weight has a common lower floor when
the two physical contact values do. -/
theorem nearestContactWeight_floor
    {ρ : ℝ → ℝ} {δ L τ c y : ℝ}
    (hτ : τ = δ * L) (hzero : c ≤ ρ 0) (hcontact : c ≤ ρ τ) :
    c ≤ nearestContactWeight ρ δ L y := by
  rcases scaled_nearestContact_eq_zero_or_tau (δ := δ) (l := L) (y := y) hτ with h | h
  · rw [nearestContactWeight, h]
    exact hzero
  · rw [nearestContactWeight, h]
    exact hcontact

/-- A global Hölder error estimate gives a half-value lower floor once its
error at the second contact is at most half the value at zero.  This is only
scalar algebra; it neither integrates a weighted kernel nor selects a law. -/
theorem rho_half_le_rho_of_holder_error
    {ρ : ℝ → ℝ} {A α τ : ℝ}
    (hholder : ∀ x z : ℝ, |ρ x - ρ z| ≤ A * |x - z| ^ α)
    (herror : A * |τ| ^ α ≤ ρ 0 / 2) :
    ρ 0 / 2 ≤ ρ τ := by
  have hdiff : |ρ τ - ρ 0| ≤ ρ 0 / 2 := by
    calc
      |ρ τ - ρ 0| ≤ A * |τ - 0| ^ α := hholder τ 0
      _ = A * |τ| ^ α := by rw [sub_zero]
      _ ≤ ρ 0 / 2 := herror
  have hleft : ρ 0 - ρ τ ≤ |ρ τ - ρ 0| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  linarith

/-- The explicit Hölder radius implies the scalar half-value error premise.
The strict assumptions are precisely what make the displayed radius and its
reciprocal exponent meaningful. -/
theorem holder_radius_implies_half_error
    {ρ : ℝ → ℝ} {A α τ : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hρ0 : 0 < ρ 0)
    (hτ : |τ| ≤ (ρ 0 / (2 * A)) ^ (1 / α)) :
    A * |τ| ^ α ≤ ρ 0 / 2 := by
  have hbase : 0 ≤ ρ 0 / (2 * A) := by positivity
  have hpow : |τ| ^ α ≤ ((ρ 0 / (2 * A)) ^ (1 / α)) ^ α :=
    Real.rpow_le_rpow (abs_nonneg τ) hτ hα.le
  have hpower_eq : ((ρ 0 / (2 * A)) ^ (1 / α)) ^ α = ρ 0 / (2 * A) := by
    simpa only [one_div] using Real.rpow_inv_rpow hbase (ne_of_gt hα)
  calc
    A * |τ| ^ α ≤ A * (ρ 0 / (2 * A)) := by
      rw [← hpower_eq]
      exact mul_le_mul_of_nonneg_left hpow hA.le
    _ = ρ 0 / 2 := by field_simp [ne_of_gt hA]

/-- The explicit Hölder radius gives the second physical contact the same
half-value lower floor. -/
theorem rho_half_le_rho_of_holder_radius
    {ρ : ℝ → ℝ} {A α τ : ℝ}
    (hholder : ∀ x z : ℝ, |ρ x - ρ z| ≤ A * |x - z| ^ α)
    (hA : 0 < A) (hα : 0 < α) (hρ0 : 0 < ρ 0)
    (hτ : |τ| ≤ (ρ 0 / (2 * A)) ^ (1 / α)) :
    ρ 0 / 2 ≤ ρ τ := by
  exact rho_half_le_rho_of_holder_error hholder
    (holder_radius_implies_half_error hA hα hρ0 hτ)

/-- Combining the scalar Hölder radius with the exact two-value selector
gives a lower bound for the selected weighted normalizer, still conditional
on integrability of the selected weighted kernel. -/
theorem rho_half_mul_H_le_integral_nearestContactWeight_mul_h_of_holder_radius
    {m n : ℕ} {ρ : ℝ → ℝ} {δ L τ A α : ℝ}
    (hm : 0 < m) (hn : 0 < n)
    (hτeq : τ = δ * L)
    (hholder : ∀ x z : ℝ, |ρ x - ρ z| ≤ A * |x - z| ^ α)
    (hA : 0 < A) (hα : 0 < α) (hρ0 : 0 < ρ 0)
    (hτsmall : |τ| ≤ (ρ 0 / (2 * A)) ^ (1 / α))
    (hweighted : Integrable (fun y : ℝ =>
      nearestContactWeight ρ δ L y * h m n L y) volume) :
    (ρ 0 / 2) * H m n L ≤ ∫ y : ℝ,
      nearestContactWeight ρ δ L y * h m n L y := by
  apply c_mul_H_le_integral_branchWeight_mul_h hm hn (by linarith) hweighted
  exact fun y => nearestContactWeight_floor hτeq (by linarith)
    (rho_half_le_rho_of_holder_radius hholder hA hα hρ0 hτsmall)

/-- Under the same Hölder radius and integrability premise, the selected
weighted normalizer is strictly positive. -/
theorem integral_nearestContactWeight_mul_h_pos_of_holder_radius
    {m n : ℕ} {ρ : ℝ → ℝ} {δ L τ A α : ℝ}
    (hm : 0 < m) (hn : 0 < n)
    (hτeq : τ = δ * L)
    (hholder : ∀ x z : ℝ, |ρ x - ρ z| ≤ A * |x - z| ^ α)
    (hA : 0 < A) (hα : 0 < α) (hρ0 : 0 < ρ 0)
    (hτsmall : |τ| ≤ (ρ 0 / (2 * A)) ^ (1 / α))
    (hweighted : Integrable (fun y : ℝ =>
      nearestContactWeight ρ δ L y * h m n L y) volume) :
    0 < ∫ y : ℝ, nearestContactWeight ρ δ L y * h m n L y := by
  have hlower := rho_half_mul_H_le_integral_nearestContactWeight_mul_h_of_holder_radius
    hm hn hτeq hholder hA hα hρ0 hτsmall hweighted
  exact (mul_pos (by linarith) (H_pos_allSeparation hm hn)).trans_le hlower

/-- The selected branch-weight form of the lower normalizer bound.  Its
integrability premise is retained explicitly. -/
theorem c_mul_H_le_integral_nearestContactWeight_mul_h
    {m n : ℕ} {ρ : ℝ → ℝ} {δ L τ c : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hc : 0 ≤ c)
    (hτ : τ = δ * L) (hzero : c ≤ ρ 0) (hcontact : c ≤ ρ τ)
    (hweighted : Integrable (fun y : ℝ =>
      nearestContactWeight ρ δ L y * h m n L y) volume) :
    c * H m n L ≤ ∫ y : ℝ,
      nearestContactWeight ρ δ L y * h m n L y := by
  exact c_mul_H_le_integral_branchWeight_mul_h hm hn hc hweighted
    (fun y => nearestContactWeight_floor hτ hzero hcontact)

/-- A strictly positive common physical-contact floor makes the selected
literal weighted normalizer strictly positive. -/
theorem integral_nearestContactWeight_mul_h_pos
    {m n : ℕ} {ρ : ℝ → ℝ} {δ L τ c : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hc : 0 < c)
    (hτ : τ = δ * L) (hzero : c ≤ ρ 0) (hcontact : c ≤ ρ τ)
    (hweighted : Integrable (fun y : ℝ =>
      nearestContactWeight ρ δ L y * h m n L y) volume) :
    0 < ∫ y : ℝ, nearestContactWeight ρ δ L y * h m n L y := by
  exact integral_branchWeight_mul_h_pos hm hn hc hweighted
    (fun y => nearestContactWeight_floor hτ hzero hcontact)

#print axioms c_mul_H_le_integral_branchWeight_mul_h
#print axioms integral_branchWeight_mul_h_pos
#print axioms nearestContactWeight_floor
#print axioms rho_half_le_rho_of_holder_error
#print axioms holder_radius_implies_half_error
#print axioms rho_half_le_rho_of_holder_radius
#print axioms rho_half_mul_H_le_integral_nearestContactWeight_mul_h_of_holder_radius
#print axioms integral_nearestContactWeight_mul_h_pos_of_holder_radius
#print axioms c_mul_H_le_integral_nearestContactWeight_mul_h
#print axioms integral_nearestContactWeight_mul_h_pos

end

end VPSP.R4BranchWeightLowerNormalizer20260924
