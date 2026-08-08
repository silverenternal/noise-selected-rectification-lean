import Research.NoiseSelectedRectification.P1FiniteNormalGaussianMass

/-!
# Finite-rank nonlinear normal-form energy bridge

For an arbitrary finite normal rank, this module converts a quantitative
linear-frame lower bound plus a quadratic nonlinear remainder into the actual
residual-energy inequality consumed by `P1FiniteNormalGaussianMass`.

The coordinate energy is written explicitly as a sum of squares.  This avoids
silently using the sup norm of a function space in place of the Euclidean
normal norm.  The only remaining geometric input is therefore an actual
normal frame/coordinate construction which proves the stated linear and
quadratic estimates.
-/

namespace VPSP.P1FiniteNormalQuadraticEnvelope

open MeasureTheory Set
open scoped BigOperators
open VPSP.P1FiniteNormalGaussianMass

noncomputable section

variable {G : Type*} [NormedAddCommGroup G]

/-- Euclidean squared length of a finite normal-coordinate vector. -/
def finiteNormalEnergy {q : ℕ} (z : FiniteNormalCoordinate q) : ℝ :=
  ∑ i, z i ^ 2

theorem finiteNormalEnergy_nonneg {q : ℕ} (z : FiniteNormalCoordinate q) :
    0 ≤ finiteNormalEnergy z := by
  unfold finiteNormalEnergy
  exact Finset.sum_nonneg fun i _ => sq_nonneg (z i)

theorem finiteNormalEnergy_sqrt_sq {q : ℕ} (z : FiniteNormalCoordinate q) :
    (Real.sqrt (finiteNormalEnergy z)) ^ 2 = finiteNormalEnergy z :=
  Real.sq_sqrt (finiteNormalEnergy_nonneg z)

/-- A nonlinear normal form on a certified Euclidean window cannot lose more
than half of its uniform linear normal scale.  This is the finite-rank
analogue of the scalar quadratic envelope, but the normal norm is the literal
coordinate `sqrt(sum_i z_i^2)`. -/
theorem finiteNormal_energy_lower_of_linear_scale_and_quadratic_remainder
    {q : ℕ} (f ell : FiniteNormalCoordinate q → G) (a L : ℝ)
    (z : FiniteNormalCoordinate q)
    (ha : 0 < a) (hL : 0 ≤ L)
    (hlinear : a * Real.sqrt (finiteNormalEnergy z) ≤ ‖ell z‖)
    (hremainder : ‖f z - ell z‖ ≤ L * finiteNormalEnergy z)
    (hwindow : Real.sqrt (finiteNormalEnergy z) ≤ a / (2 * (L + 1))) :
    ∑ i, (a / 2) ^ 2 * z i ^ 2 ≤ ‖f z‖ ^ 2 := by
  have henergy : 0 ≤ finiteNormalEnergy z := finiteNormalEnergy_nonneg z
  have hnorm : 0 ≤ Real.sqrt (finiteNormalEnergy z) := Real.sqrt_nonneg _
  have hLone : 0 < L + 1 := by linarith
  have hsmall : L * Real.sqrt (finiteNormalEnergy z) ≤ a / 2 := by
    calc
      L * Real.sqrt (finiteNormalEnergy z) ≤
          L * (a / (2 * (L + 1))) := by gcongr
      _ ≤ (L + 1) * (a / (2 * (L + 1))) := by
        gcongr
        linarith
      _ = a / 2 := by field_simp [ne_of_gt hLone]
  have hrem : ‖f z - ell z‖ ≤ (a / 2) * Real.sqrt (finiteNormalEnergy z) := by
    calc
      ‖f z - ell z‖ ≤ L * finiteNormalEnergy z := hremainder
      _ = (L * Real.sqrt (finiteNormalEnergy z)) * Real.sqrt (finiteNormalEnergy z) := by
        nth_rewrite 1 [← finiteNormalEnergy_sqrt_sq z]
        ring
      _ ≤ (a / 2) * Real.sqrt (finiteNormalEnergy z) :=
        mul_le_mul_of_nonneg_right hsmall hnorm
  have htriangle : ‖ell z‖ ≤ ‖f z‖ + ‖f z - ell z‖ := by
    calc
      ‖ell z‖ = ‖f z - (f z - ell z)‖ := by congr 1; abel
      _ ≤ ‖f z‖ + ‖f z - ell z‖ := norm_sub_le _ _
  have hlower : (a / 2) * Real.sqrt (finiteNormalEnergy z) ≤ ‖f z‖ := by
    nlinarith [hlinear, htriangle, hrem]
  have hbase : 0 ≤ (a / 2) * Real.sqrt (finiteNormalEnergy z) := by positivity
  have hsq : ((a / 2) * Real.sqrt (finiteNormalEnergy z)) ^ 2 ≤ ‖f z‖ ^ 2 :=
    (sq_le_sq₀ hbase (norm_nonneg _)).mpr hlower
  calc
    ∑ i, (a / 2) ^ 2 * z i ^ 2 = (a / 2) ^ 2 * finiteNormalEnergy z := by
      unfold finiteNormalEnergy
      rw [Finset.mul_sum]
    _ = ((a / 2) * Real.sqrt (finiteNormalEnergy z)) ^ 2 := by
      rw [mul_pow, finiteNormalEnergy_sqrt_sq z]
    _ ≤ ‖f z‖ ^ 2 := hsq

/-- The previous energy bridge immediately supplies the rank-generic
nonlinear likelihood envelope with a common normal scale in every frame
direction. -/
theorem finiteNormal_gaussianLikelihood_le_of_linear_scale_and_quadratic_remainder
    {q : ℕ} (f ell : FiniteNormalCoordinate q → G) (a L epsilon : ℝ)
    (z : FiniteNormalCoordinate q)
    (ha : 0 < a) (hL : 0 ≤ L) (hepsilon : 0 < epsilon)
    (hlinear : a * Real.sqrt (finiteNormalEnergy z) ≤ ‖ell z‖)
    (hremainder : ‖f z - ell z‖ ≤ L * finiteNormalEnergy z)
    (hwindow : Real.sqrt (finiteNormalEnergy z) ≤ a / (2 * (L + 1))) :
    Real.exp (-(‖f z‖ ^ 2) / (2 * epsilon ^ 2)) ≤
      finiteNormalGaussianProfile
        (fun _ : Fin q => (a / 2) ^ 2 / (2 * epsilon ^ 2)) z := by
  apply gaussianLikelihood_le_of_finiteNormalEnergyLower f (fun _ : Fin q => a)
    epsilon z hepsilon
  simpa only using finiteNormal_energy_lower_of_linear_scale_and_quadratic_remainder
    f ell a L z ha hL hlinear hremainder hwindow

/-- A setwise version of the nonlinear finite-rank normal-form bound.  It
exposes every geometric premise, so no caller can turn a local Taylor bound
into a global mass estimate without proving its window and integrability. -/
theorem finiteNormal_gaussianSetMass_of_linear_scale_and_quadratic_remainder
    {q : ℕ} (f ell : FiniteNormalCoordinate q → G) (a L epsilon : ℝ)
    (s : Set (FiniteNormalCoordinate q))
    (ha : 0 < a) (hL : 0 ≤ L) (hepsilon : 0 < epsilon)
    (hs : MeasurableSet s)
    (hintegrable : IntegrableOn (fun z : FiniteNormalCoordinate q =>
      Real.exp (-(‖f z‖ ^ 2) / (2 * epsilon ^ 2))) s volume)
    (hlinear : ∀ z ∈ s, a * Real.sqrt (finiteNormalEnergy z) ≤ ‖ell z‖)
    (hremainder : ∀ z ∈ s, ‖f z - ell z‖ ≤ L * finiteNormalEnergy z)
    (hwindow : ∀ z ∈ s,
      Real.sqrt (finiteNormalEnergy z) ≤ a / (2 * (L + 1))) :
    ∫ z in s, Real.exp (-(‖f z‖ ^ 2) / (2 * epsilon ^ 2)) ∂volume ≤
      ∏ _ : Fin q, (2 * Real.sqrt (2 * Real.pi) * epsilon) / a := by
  apply gaussianSetMass_of_finiteNormalEnergyLower f (fun _ : Fin q => a) epsilon s
    (fun _ => ha) hepsilon hs hintegrable
  intro z hz
  simpa only using finiteNormal_energy_lower_of_linear_scale_and_quadratic_remainder
    f ell a L z ha hL (hlinear z hz) (hremainder z hz) (hwindow z hz)

end

end VPSP.P1FiniteNormalQuadraticEnvelope

#print axioms VPSP.P1FiniteNormalQuadraticEnvelope.finiteNormal_energy_lower_of_linear_scale_and_quadratic_remainder
#print axioms VPSP.P1FiniteNormalQuadraticEnvelope.finiteNormal_gaussianLikelihood_le_of_linear_scale_and_quadratic_remainder
#print axioms VPSP.P1FiniteNormalQuadraticEnvelope.finiteNormal_gaussianSetMass_of_linear_scale_and_quadratic_remainder
