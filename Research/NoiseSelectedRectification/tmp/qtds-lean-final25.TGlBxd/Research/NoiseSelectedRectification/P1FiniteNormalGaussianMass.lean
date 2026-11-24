import Mathlib.MeasureTheory.Integral.Pi
import Research.NoiseSelectedRectification.P1GaussianNormalProfile

/-!
# Finite-codimension Gaussian normal mass from an actual residual

This module is the rank-generic replacement for an endless list of
codimension-specific Gaussian calculations.  For every finite normal rank
`q`, it proves that an *actual nonlinear residual-energy lower bound* yields
the exact product normal scale

`prod_i (2 * sqrt(2*pi) * epsilon / a_i)`.

It deliberately does not call the product of the `a_i` a rectangular
Jacobian.  A nonlinear normal-frame/coarea theorem must still derive the
energy inequality and connect the frame to `sqrt(det(A^* A))` for the
underlying map.  This result supplies the analytic normal-integration leg of
that future bridge for arbitrary finite rank.
-/

namespace VPSP.P1FiniteNormalGaussianMass

open MeasureTheory Set
open scoped BigOperators
open VPSP.P1GaussianNormalProfile

noncomputable section

variable {G : Type*} [NormedAddCommGroup G]

/-- Product normal coordinates for an arbitrary finite normal rank. -/
abbrev FiniteNormalCoordinate (q : ℕ) : Type := Fin q → ℝ

/-- The anisotropic product Gaussian in finite normal coordinates. -/
def finiteNormalGaussianProfile {q : ℕ} (b : Fin q → ℝ)
    (z : FiniteNormalCoordinate q) : ℝ :=
  ∏ i, Real.exp (-(b i * z i ^ 2))

theorem integrable_finiteNormalGaussianProfile {q : ℕ} {b : Fin q → ℝ}
    (hb : ∀ i, 0 < b i) :
    Integrable (finiteNormalGaussianProfile b) volume := by
  have hfactor : ∀ i, Integrable (fun x : ℝ => Real.exp (-(b i * x ^ 2))) volume := by
    intro i
    convert integrable_exp_neg_mul_sq (hb i) using 1
    funext x
    congr 1
    ring
  rw [volume_pi]
  exact Integrable.fin_nat_prod (μ := fun _ : Fin q => volume) hfactor

theorem integral_finiteNormalGaussianProfile {q : ℕ} (b : Fin q → ℝ) :
    ∫ z : FiniteNormalCoordinate q, finiteNormalGaussianProfile b z ∂volume =
      ∏ i, Real.sqrt (Real.pi / b i) := by
  rw [volume_pi]
  change ∫ z : Fin q → ℝ, ∏ i, Real.exp (-(b i * z i ^ 2))
      ∂Measure.pi (fun _ : Fin q => volume) = _
  calc
    ∫ z : Fin q → ℝ, ∏ i, Real.exp (-(b i * z i ^ 2))
        ∂Measure.pi (fun _ : Fin q => volume) =
        ∏ i, ∫ x : ℝ, Real.exp (-(b i * x ^ 2)) ∂volume := by
      exact integral_fintype_prod_eq_prod (μ := fun _ : Fin q => volume)
        (fun i : Fin q => fun x : ℝ => Real.exp (-(b i * x ^ 2)))
    _ = ∏ i, Real.sqrt (Real.pi / b i) := by
      apply Finset.prod_congr rfl
      intro i _
      have hform : (fun x : ℝ => Real.exp (-(b i * x ^ 2))) =
          (fun x : ℝ => Real.exp (-b i * x ^ 2)) := by
        funext x
        congr 1
        ring
      rw [hform, integral_gaussian]

/-- A lower bound on the actual residual energy in independent normal-frame
coordinates controls the nonlinear likelihood by the finite product Gaussian.
-/
theorem gaussianLikelihood_le_of_finiteNormalEnergyLower
    {q : ℕ} (residual : FiniteNormalCoordinate q → G) (a : Fin q → ℝ)
    (epsilon : ℝ) (z : FiniteNormalCoordinate q) (hepsilon : 0 < epsilon)
    (henergy : ∑ i, (a i / 2) ^ 2 * z i ^ 2 ≤ ‖residual z‖ ^ 2) :
    Real.exp (-(‖residual z‖ ^ 2) / (2 * epsilon ^ 2)) ≤
      finiteNormalGaussianProfile
        (fun i => (a i / 2) ^ 2 / (2 * epsilon ^ 2)) z := by
  unfold finiteNormalGaussianProfile
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hden : 0 < 2 * epsilon ^ 2 := by positivity
  have hdiv :
      (∑ i, (a i / 2) ^ 2 * z i ^ 2) / (2 * epsilon ^ 2) ≤
        ‖residual z‖ ^ 2 / (2 * epsilon ^ 2) :=
    div_le_div_of_nonneg_right henergy hden.le
  calc
    -(‖residual z‖ ^ 2) / (2 * epsilon ^ 2) =
        -(‖residual z‖ ^ 2 / (2 * epsilon ^ 2)) := by ring
    _ ≤ -((∑ i, (a i / 2) ^ 2 * z i ^ 2) / (2 * epsilon ^ 2)) := by
      exact neg_le_neg hdiv
    _ = ∑ i, -(((a i / 2) ^ 2 / (2 * epsilon ^ 2)) * z i ^ 2) := by
      have hsum_div :
          ∑ i, ((a i / 2) ^ 2 * z i ^ 2) / (2 * epsilon ^ 2) =
            (∑ i, (a i / 2) ^ 2 * z i ^ 2) / (2 * epsilon ^ 2) := by
        rw [Finset.sum_div]
      calc
        -((∑ i, (a i / 2) ^ 2 * z i ^ 2) / (2 * epsilon ^ 2)) =
            -(∑ i, ((a i / 2) ^ 2 * z i ^ 2) / (2 * epsilon ^ 2)) := by
          rw [hsum_div]
        _ = ∑ i, -(((a i / 2) ^ 2 * z i ^ 2) / (2 * epsilon ^ 2)) := by
          rw [Finset.sum_neg_distrib]
        _ = ∑ i, -(((a i / 2) ^ 2 / (2 * epsilon ^ 2)) * z i ^ 2) := by
          apply Finset.sum_congr rfl
          intro i _
          ring

/-- The rank-generic normal-mass theorem.  The integration region is left
arbitrary: a chart may use a rectangular, curved, or chart-restricted normal
window, provided the actual residual energy lower bound and integrability are
proved there. -/
theorem gaussianSetMass_of_finiteNormalEnergyLower
    {q : ℕ} (residual : FiniteNormalCoordinate q → G) (a : Fin q → ℝ)
    (epsilon : ℝ) (s : Set (FiniteNormalCoordinate q))
    (ha : ∀ i, 0 < a i) (hepsilon : 0 < epsilon)
    (hs : MeasurableSet s)
    (hintegrable : IntegrableOn (fun z : FiniteNormalCoordinate q =>
      Real.exp (-(‖residual z‖ ^ 2) / (2 * epsilon ^ 2))) s volume)
    (henergy : ∀ z ∈ s, ∑ i, (a i / 2) ^ 2 * z i ^ 2 ≤ ‖residual z‖ ^ 2) :
    ∫ z in s, Real.exp (-(‖residual z‖ ^ 2) / (2 * epsilon ^ 2)) ∂volume ≤
      ∏ i, (2 * Real.sqrt (2 * Real.pi) * epsilon) / a i := by
  let b : Fin q → ℝ := fun i => (a i / 2) ^ 2 / (2 * epsilon ^ 2)
  have hb : ∀ i, 0 < b i := by
    intro i
    dsimp [b]
    exact div_pos
      (sq_pos_of_pos (div_pos (ha i) (by norm_num)))
      (by positivity)
  have hmajorant : Integrable (finiteNormalGaussianProfile b) volume :=
    integrable_finiteNormalGaussianProfile hb
  calc
    ∫ z in s, Real.exp (-(‖residual z‖ ^ 2) / (2 * epsilon ^ 2)) ∂volume ≤
        ∫ z in s, finiteNormalGaussianProfile b z ∂volume := by
      apply setIntegral_mono_on hintegrable hmajorant.integrableOn hs
      intro z hz
      exact gaussianLikelihood_le_of_finiteNormalEnergyLower residual a epsilon z hepsilon
        (henergy z hz)
    _ ≤ ∫ z : FiniteNormalCoordinate q, finiteNormalGaussianProfile b z ∂volume := by
      apply setIntegral_le_integral hmajorant
      exact ae_of_all volume fun z =>
        Finset.prod_nonneg fun i _ => Real.exp_nonneg _
    _ = ∏ i, Real.sqrt (Real.pi / b i) :=
      integral_finiteNormalGaussianProfile b
    _ = ∏ i, (2 * Real.sqrt (2 * Real.pi) * epsilon) / a i := by
      apply Finset.prod_congr rfl
      intro i _
      rw [show b i = (a i / 2) ^ 2 / (2 * epsilon ^ 2) by rfl,
        gaussianMass_halfLinearScale (ha i) hepsilon]

end

end VPSP.P1FiniteNormalGaussianMass

#print axioms VPSP.P1FiniteNormalGaussianMass.integral_finiteNormalGaussianProfile
#print axioms VPSP.P1FiniteNormalGaussianMass.gaussianLikelihood_le_of_finiteNormalEnergyLower
#print axioms VPSP.P1FiniteNormalGaussianMass.gaussianSetMass_of_finiteNormalEnergyLower
