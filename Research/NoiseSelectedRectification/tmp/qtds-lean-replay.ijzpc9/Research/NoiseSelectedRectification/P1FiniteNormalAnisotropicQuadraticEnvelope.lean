import Research.NoiseSelectedRectification.P1FiniteNormalGaussianMass

/-!
# Anisotropic finite-rank nonlinear normal-form energy bridge

The minimum normal scale controls the nonlinear quadratic window, while the
individual frame scales remain in the final Gaussian product.  This is the
finite-rank form needed to keep a prospective coarea weight from being
coarsened to a power of the smallest singular value.
-/

namespace VPSP.P1FiniteNormalAnisotropicQuadraticEnvelope

open MeasureTheory Set
open scoped BigOperators
open VPSP.P1FiniteNormalGaussianMass

noncomputable section

variable {G : Type*} [NormedAddCommGroup G]

def finiteWeightedNormalEnergy {q : ℕ} (a : Fin q → ℝ)
    (z : FiniteNormalCoordinate q) : ℝ :=
  ∑ i, (a i) ^ 2 * z i ^ 2

theorem finiteWeightedNormalEnergy_nonneg {q : ℕ} (a : Fin q → ℝ)
    (z : FiniteNormalCoordinate q) :
    0 ≤ finiteWeightedNormalEnergy a z := by
  unfold finiteWeightedNormalEnergy
  exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- A positive floor on all frame scales turns the unweighted Euclidean
coordinate radius into the weighted normal energy radius. -/
theorem floor_times_finiteNormalRadius_le_weightedRadius
    {q : ℕ} (a : Fin q → ℝ) (aFloor : ℝ) (z : FiniteNormalCoordinate q)
    (haFloor : 0 < aFloor) (hfloor : ∀ i, aFloor ≤ a i) :
    aFloor * Real.sqrt (∑ i, z i ^ 2) ≤
      Real.sqrt (finiteWeightedNormalEnergy a z) := by
  have henergy : 0 ≤ ∑ i, z i ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hweighted : 0 ≤ finiteWeightedNormalEnergy a z :=
    finiteWeightedNormalEnergy_nonneg a z
  have hterm : ∀ i : Fin q, aFloor ^ 2 * z i ^ 2 ≤ a i ^ 2 * z i ^ 2 := by
    intro i
    have hai : 0 ≤ a i := (haFloor.le.trans (hfloor i))
    have hsq : aFloor ^ 2 ≤ a i ^ 2 :=
      (sq_le_sq₀ haFloor.le hai).mpr (hfloor i)
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hsum : ∑ i, aFloor ^ 2 * z i ^ 2 ≤ ∑ i, a i ^ 2 * z i ^ 2 :=
    Finset.sum_le_sum fun i _ => hterm i
  apply (sq_le_sq₀ (mul_nonneg haFloor.le (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)).mp
  calc
    (aFloor * Real.sqrt (∑ i, z i ^ 2)) ^ 2 = aFloor ^ 2 * (∑ i, z i ^ 2) := by
      rw [mul_pow, Real.sq_sqrt henergy]
    _ = ∑ i, aFloor ^ 2 * z i ^ 2 := by rw [Finset.mul_sum]
    _ ≤ ∑ i, a i ^ 2 * z i ^ 2 := hsum
    _ = finiteWeightedNormalEnergy a z := rfl
    _ = (Real.sqrt (finiteWeightedNormalEnergy a z)) ^ 2 :=
      (Real.sq_sqrt hweighted).symm

/-- Linear anisotropic normal energy plus a quadratic nonlinear remainder
gives a half-scale lower bound for the actual residual energy.  The remainder
window uses only `aFloor`, while the conclusion keeps every `a_i`. -/
theorem anisotropic_energy_lower_of_linear_scale_and_quadratic_remainder
    {q : ℕ} (f ell : FiniteNormalCoordinate q → G)
    (a : Fin q → ℝ) (aFloor L : ℝ) (z : FiniteNormalCoordinate q)
    (haFloor : 0 < aFloor) (hfloor : ∀ i, aFloor ≤ a i) (hL : 0 ≤ L)
    (hlinear : Real.sqrt (finiteWeightedNormalEnergy a z) ≤ ‖ell z‖)
    (hremainder : ‖f z - ell z‖ ≤ L * (∑ i, z i ^ 2))
    (hwindow : Real.sqrt (∑ i, z i ^ 2) ≤ aFloor / (2 * (L + 1))) :
    ∑ i, (a i / 2) ^ 2 * z i ^ 2 ≤ ‖f z‖ ^ 2 := by
  have henergy : 0 ≤ ∑ i, z i ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hweighted : 0 ≤ finiteWeightedNormalEnergy a z :=
    finiteWeightedNormalEnergy_nonneg a z
  have hLone : 0 < L + 1 := by linarith
  have hsmall : L * Real.sqrt (∑ i, z i ^ 2) ≤ aFloor / 2 := by
    calc
      L * Real.sqrt (∑ i, z i ^ 2) ≤ L * (aFloor / (2 * (L + 1))) := by gcongr
      _ ≤ (L + 1) * (aFloor / (2 * (L + 1))) := by
        gcongr
        linarith
      _ = aFloor / 2 := by field_simp [ne_of_gt hLone]
  have hfloorRadius := floor_times_finiteNormalRadius_le_weightedRadius
    a aFloor z haFloor hfloor
  have hrem : ‖f z - ell z‖ ≤ Real.sqrt (finiteWeightedNormalEnergy a z) / 2 := by
    calc
      ‖f z - ell z‖ ≤ L * (∑ i, z i ^ 2) := hremainder
      _ = (L * Real.sqrt (∑ i, z i ^ 2)) * Real.sqrt (∑ i, z i ^ 2) := by
        nth_rewrite 1 [← Real.sq_sqrt henergy]
        ring
      _ ≤ (aFloor / 2) * Real.sqrt (∑ i, z i ^ 2) :=
        mul_le_mul_of_nonneg_right hsmall (Real.sqrt_nonneg _)
      _ = (aFloor * Real.sqrt (∑ i, z i ^ 2)) / 2 := by ring
      _ ≤ Real.sqrt (finiteWeightedNormalEnergy a z) / 2 := by gcongr
  have htriangle : ‖ell z‖ ≤ ‖f z‖ + ‖f z - ell z‖ := by
    calc
      ‖ell z‖ = ‖f z - (f z - ell z)‖ := by congr 1; abel
      _ ≤ ‖f z‖ + ‖f z - ell z‖ := norm_sub_le _ _
  have hlower : Real.sqrt (finiteWeightedNormalEnergy a z) / 2 ≤ ‖f z‖ := by
    nlinarith [hlinear, htriangle, hrem]
  have hbase : 0 ≤ Real.sqrt (finiteWeightedNormalEnergy a z) / 2 := by positivity
  have hsq : (Real.sqrt (finiteWeightedNormalEnergy a z) / 2) ^ 2 ≤ ‖f z‖ ^ 2 :=
    (sq_le_sq₀ hbase (norm_nonneg _)).mpr hlower
  calc
    ∑ i, (a i / 2) ^ 2 * z i ^ 2 = finiteWeightedNormalEnergy a z / 4 := by
      unfold finiteWeightedNormalEnergy
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (Real.sqrt (finiteWeightedNormalEnergy a z) / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hweighted]
      norm_num
    _ ≤ ‖f z‖ ^ 2 := hsq

/-- The associated arbitrary-rank nonlinear Gaussian mass bound retains the
product of the individual normal scales. -/
theorem anisotropic_gaussianSetMass_of_linear_scale_and_quadratic_remainder
    {q : ℕ} (f ell : FiniteNormalCoordinate q → G)
    (a : Fin q → ℝ) (aFloor L epsilon : ℝ) (s : Set (FiniteNormalCoordinate q))
    (haFloor : 0 < aFloor) (hfloor : ∀ i, aFloor ≤ a i) (hL : 0 ≤ L)
    (hepsilon : 0 < epsilon) (hs : MeasurableSet s)
    (hintegrable : IntegrableOn (fun z : FiniteNormalCoordinate q =>
      Real.exp (-(‖f z‖ ^ 2) / (2 * epsilon ^ 2))) s volume)
    (hlinear : ∀ z ∈ s, Real.sqrt (finiteWeightedNormalEnergy a z) ≤ ‖ell z‖)
    (hremainder : ∀ z ∈ s, ‖f z - ell z‖ ≤ L * (∑ i, z i ^ 2))
    (hwindow : ∀ z ∈ s,
      Real.sqrt (∑ i, z i ^ 2) ≤ aFloor / (2 * (L + 1))) :
    ∫ z in s, Real.exp (-(‖f z‖ ^ 2) / (2 * epsilon ^ 2)) ∂volume ≤
      ∏ i, (2 * Real.sqrt (2 * Real.pi) * epsilon) / a i := by
  apply gaussianSetMass_of_finiteNormalEnergyLower f a epsilon s
    (fun i => lt_of_lt_of_le haFloor (hfloor i)) hepsilon hs hintegrable
  intro z hz
  exact anisotropic_energy_lower_of_linear_scale_and_quadratic_remainder
    f ell a aFloor L z haFloor hfloor hL (hlinear z hz)
      (hremainder z hz) (hwindow z hz)

end

end VPSP.P1FiniteNormalAnisotropicQuadraticEnvelope

#print axioms VPSP.P1FiniteNormalAnisotropicQuadraticEnvelope.floor_times_finiteNormalRadius_le_weightedRadius
#print axioms VPSP.P1FiniteNormalAnisotropicQuadraticEnvelope.anisotropic_energy_lower_of_linear_scale_and_quadratic_remainder
#print axioms VPSP.P1FiniteNormalAnisotropicQuadraticEnvelope.anisotropic_gaussianSetMass_of_linear_scale_and_quadratic_remainder
