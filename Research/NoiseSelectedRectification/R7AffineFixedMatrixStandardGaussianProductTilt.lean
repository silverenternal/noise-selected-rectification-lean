import Research.NoiseSelectedRectification.R7AffineFixedMatrixBoundedTiltCutoffTail

/-!
# Standard finite-coordinate Gaussian product tilt for fixed affine R7 tails

This file instantiates the bounded-tilt cutoff theorem with the literal
finite-coordinate standard Gaussian product density.  Coordinates are taken
through `EuclideanSpace.equiv (Fin q) ℝ`; no claim identifies this auxiliary
prior with any manuscript product prior or with a nonlinear phase model.
-/

namespace VPSP.R7AffineFixedMatrixStandardGaussianProductTilt

open Filter Topology MeasureTheory Set Matrix
open VPSP.R7AffineFixedMatrixBoundedTiltCutoffTail
open VPSP.R7AffineBranchFixedMatrixPhaseBridge
open VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms
open VPSP.R7FixedBranchCutoffStability

noncomputable section

/-- Literal finite-coordinate standard Gaussian product density (without its
constant normalizer) on Euclidean space. -/
def standardGaussianProductTilt {q : ℕ} (x : EuclideanSpace ℝ (Fin q)) : ℝ :=
  ∏ i, Real.exp (-((EuclideanSpace.equiv (Fin q) ℝ x i) ^ 2) / 2)

/-- The normalized literal finite-coordinate `N(0,1)` product-prior density.
The preceding `standardGaussianProductTilt` is its unnormalized kernel. -/
def standardGaussianCoordinatePriorDensity {q : ℕ}
    (x : EuclideanSpace ℝ (Fin q)) : ℝ :=
  ∏ i, (Real.sqrt (2 * Real.pi))⁻¹ *
    Real.exp (-((EuclideanSpace.equiv (Fin q) ℝ x i) ^ 2) / 2)

/-- A uniform finite bound for the normalized coordinate-product density. -/
def standardGaussianCoordinatePriorBound (q : ℕ) : ℝ :=
  ∏ _ : Fin q, (Real.sqrt (2 * Real.pi))⁻¹

private theorem standardGaussianCoordinateFactor_nonneg :
    0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity

private theorem standardGaussianCoordinateFactor_pos :
    0 < (Real.sqrt (2 * Real.pi))⁻¹ := by
  positivity

theorem standardGaussianCoordinatePriorDensity_pos {q : ℕ}
    (x : EuclideanSpace ℝ (Fin q)) :
    0 < standardGaussianCoordinatePriorDensity x := by
  unfold standardGaussianCoordinatePriorDensity
  exact Finset.prod_pos fun i _ =>
    mul_pos standardGaussianCoordinateFactor_pos (Real.exp_pos _)

theorem standardGaussianCoordinatePriorDensity_nonneg {q : ℕ}
    (x : EuclideanSpace ℝ (Fin q)) :
    0 ≤ standardGaussianCoordinatePriorDensity x :=
  (standardGaussianCoordinatePriorDensity_pos x).le

theorem standardGaussianCoordinatePriorBound_nonneg (q : ℕ) :
    0 ≤ standardGaussianCoordinatePriorBound q := by
  unfold standardGaussianCoordinatePriorBound
  exact Finset.prod_nonneg fun _ _ => standardGaussianCoordinateFactor_nonneg

theorem abs_standardGaussianCoordinatePriorDensity_le_bound {q : ℕ}
    (x : EuclideanSpace ℝ (Fin q)) :
    |standardGaussianCoordinatePriorDensity x| ≤ standardGaussianCoordinatePriorBound q := by
  rw [abs_of_nonneg (standardGaussianCoordinatePriorDensity_nonneg x)]
  unfold standardGaussianCoordinatePriorDensity standardGaussianCoordinatePriorBound
  apply Finset.prod_le_prod
  · intro i _
    exact mul_nonneg standardGaussianCoordinateFactor_nonneg (Real.exp_pos _).le
  · intro i _
    apply mul_le_of_le_one_right standardGaussianCoordinateFactor_nonneg
    apply Real.exp_le_one_iff.mpr
    rw [neg_div]
    exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (show (0 : ℝ) ≤ 2 by norm_num))

theorem continuous_standardGaussianCoordinatePriorDensity {q : ℕ} :
    Continuous (standardGaussianCoordinatePriorDensity : EuclideanSpace ℝ (Fin q) → ℝ) := by
  unfold standardGaussianCoordinatePriorDensity
  apply continuous_finsetProd
  intro i _
  fun_prop

/-- Every coordinate factor of the standard Gaussian product tilt is positive. -/
theorem standardGaussianProductTilt_pos {q : ℕ} (x : EuclideanSpace ℝ (Fin q)) :
    0 < standardGaussianProductTilt x := by
  unfold standardGaussianProductTilt
  exact Finset.prod_pos fun i _ => Real.exp_pos _

/-- The standard Gaussian product tilt is nonnegative. -/
theorem standardGaussianProductTilt_nonneg {q : ℕ} (x : EuclideanSpace ℝ (Fin q)) :
    0 ≤ standardGaussianProductTilt x :=
  (standardGaussianProductTilt_pos x).le

/-- The literal standard Gaussian product density is at most one. -/
theorem standardGaussianProductTilt_le_one {q : ℕ} (x : EuclideanSpace ℝ (Fin q)) :
    standardGaussianProductTilt x ≤ 1 := by
  unfold standardGaussianProductTilt
  rw [← Finset.prod_const_one]
  apply Finset.prod_le_prod
  · intro i _
    exact (Real.exp_pos _).le
  · intro i _
    apply Real.exp_le_one_iff.mpr
    show -((EuclideanSpace.equiv (Fin q) ℝ x i) ^ 2) / 2 ≤ (0 : ℝ)
    rw [neg_div]
    exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (show (0 : ℝ) ≤ 2 by norm_num))

/-- Hence its absolute value is at most one. -/
theorem abs_standardGaussianProductTilt_le_one {q : ℕ} (x : EuclideanSpace ℝ (Fin q)) :
    |standardGaussianProductTilt x| ≤ 1 := by
  rw [abs_of_nonneg (standardGaussianProductTilt_nonneg x)]
  exact standardGaussianProductTilt_le_one x

/-- The finite-coordinate Gaussian product tilt is continuous. -/
theorem continuous_standardGaussianProductTilt {q : ℕ} :
    Continuous (standardGaussianProductTilt : EuclideanSpace ℝ (Fin q) → ℝ) := by
  unfold standardGaussianProductTilt
  apply continuous_finsetProd
  intro i _
  fun_prop

/-- Its literal hard-cutoff tail against every fixed invertible affine
precision-Gaussian fibre tends to zero. -/
theorem tendsto_standardGaussianProductTilt_cutoffRemainder_zero {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ} (hs : 0 < s) (hdet : A.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) :
    Tendsto (affinePrecisionTiltedCutoffRemainder standardGaussianProductTilt A s c)
      atTop (𝓝 0) := by
  exact tendsto_affinePrecisionContinuousTiltedCutoffRemainder_zero
    standardGaussianProductTilt 1 continuous_standardGaussianProductTilt (by norm_num)
    abs_standardGaussianProductTilt_le_one A hs hdet c

/-- The literal normalized finite-coordinate standard Gaussian product prior
also has vanishing hard-cutoff tail against every fixed invertible affine
precision-Gaussian fibre. -/
theorem tendsto_standardGaussianCoordinatePriorDensity_cutoffRemainder_zero {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ} (hs : 0 < s) (hdet : A.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) :
    Tendsto (affinePrecisionTiltedCutoffRemainder standardGaussianCoordinatePriorDensity A s c)
      atTop (𝓝 0) := by
  exact tendsto_affinePrecisionContinuousTiltedCutoffRemainder_zero
    standardGaussianCoordinatePriorDensity (standardGaussianCoordinatePriorBound q)
    continuous_standardGaussianCoordinatePriorDensity
    (standardGaussianCoordinatePriorBound_nonneg q)
    abs_standardGaussianCoordinatePriorDensity_le_bound A hs hdet c

/-- The weighted affine fibre mass for the literal product tilt is nonnegative. -/
theorem standardGaussianProductTiltedMass_nonneg {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) (s : ℝ)
    (c : EuclideanSpace ℝ (Fin q)) :
    0 ≤ affinePrecisionTiltedMass standardGaussianProductTilt A s c := by
  exact affinePrecisionTiltedMass_nonneg standardGaussianProductTilt
    standardGaussianProductTilt_nonneg A s c

/-- The literal product tilt has strictly positive mass against every
positive-precision invertible affine Gaussian fibre. -/
theorem standardGaussianProductTiltedMass_pos {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ} (hs : 0 < s) (hdet : A.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) :
    0 < affinePrecisionTiltedMass standardGaussianProductTilt A s c := by
  have hint : Integrable (affinePrecisionTiltedKernel standardGaussianProductTilt A s c) :=
    integrable_affinePrecisionTiltedKernel standardGaussianProductTilt 1
      continuous_standardGaussianProductTilt.aestronglyMeasurable (by norm_num)
      abs_standardGaussianProductTilt_le_one A hs hdet c
  have hnonneg : 0 ≤ affinePrecisionTiltedKernel standardGaussianProductTilt A s c := by
    intro x
    unfold affinePrecisionTiltedKernel
    exact mul_nonneg (standardGaussianProductTilt_nonneg x) (Real.exp_pos _).le
  have hsupp : Function.support (affinePrecisionTiltedKernel standardGaussianProductTilt A s c) =
      Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    rw [Function.mem_support]
    unfold affinePrecisionTiltedKernel
    exact ne_of_gt (mul_pos (standardGaussianProductTilt_pos x) (Real.exp_pos _))
  unfold affinePrecisionTiltedMass
  apply (integral_pos_iff_support_of_nonneg hnonneg hint).2
  rw [hsupp]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

/-- The normalized literal coordinate-product standard Gaussian prior has
strictly positive mass on every positive-precision invertible affine fibre. -/
theorem standardGaussianCoordinatePriorDensityTiltedMass_pos {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ} (hs : 0 < s) (hdet : A.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) :
    0 < affinePrecisionTiltedMass standardGaussianCoordinatePriorDensity A s c := by
  have hint : Integrable (affinePrecisionTiltedKernel standardGaussianCoordinatePriorDensity A s c) :=
    integrable_affinePrecisionTiltedKernel standardGaussianCoordinatePriorDensity
      (standardGaussianCoordinatePriorBound q)
      continuous_standardGaussianCoordinatePriorDensity.aestronglyMeasurable
      (standardGaussianCoordinatePriorBound_nonneg q)
      abs_standardGaussianCoordinatePriorDensity_le_bound A hs hdet c
  have hnonneg : 0 ≤ affinePrecisionTiltedKernel standardGaussianCoordinatePriorDensity A s c := by
    intro x
    unfold affinePrecisionTiltedKernel
    exact mul_nonneg (standardGaussianCoordinatePriorDensity_nonneg x) (Real.exp_pos _).le
  have hsupp : Function.support (affinePrecisionTiltedKernel standardGaussianCoordinatePriorDensity A s c) =
      Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    rw [Function.mem_support]
    unfold affinePrecisionTiltedKernel
    exact ne_of_gt (mul_pos (standardGaussianCoordinatePriorDensity_pos x) (Real.exp_pos _))
  unfold affinePrecisionTiltedMass
  apply (integral_pos_iff_support_of_nonneg hnonneg hint).2
  rw [hsupp]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

/-- It is bounded above by the unweighted fixed affine Gaussian mass. -/
theorem standardGaussianProductTiltedMass_le_unweighted {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ} (hs : 0 < s) (hdet : A.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) :
    affinePrecisionTiltedMass standardGaussianProductTilt A s c ≤
      commonPrecisionNormalizer q s * inverseDeterminantWeight A := by
  simpa using (affinePrecisionTiltedMass_le_bound standardGaussianProductTilt 1
    continuous_standardGaussianProductTilt.aestronglyMeasurable (by norm_num)
    standardGaussianProductTilt_le_one standardGaussianProductTilt_nonneg A hs hdet c)

/-- Two fixed affine branches with the literal standard Gaussian coordinate
product tilt have a hard-cutoff positive-sign mass converging to their exact
weighted-mass sign law. -/
theorem tendsto_standardGaussianProductTilt_hardCutoffPositiveSignMass {q : ℕ}
    (APlus AMinus : Matrix (Fin q) (Fin q) ℝ) {s : ℝ}
    (hs : 0 < s) (hdetPlus : APlus.det ≠ 0) (hdetMinus : AMinus.det ≠ 0)
    (cPlus cMinus : EuclideanSpace ℝ (Fin q)) :
    Tendsto (fun N => cutoffPositiveSignMass
      (affinePrecisionTiltedMass standardGaussianProductTilt APlus s cPlus)
      (affinePrecisionTiltedMass standardGaussianProductTilt AMinus s cMinus)
      (- affinePrecisionTiltedCutoffRemainder standardGaussianProductTilt APlus s cPlus N)
      (- affinePrecisionTiltedCutoffRemainder standardGaussianProductTilt AMinus s cMinus N))
      atTop
      (𝓝 (positiveSignMass (affinePrecisionTiltedMass standardGaussianProductTilt APlus s cPlus)
        (affinePrecisionTiltedMass standardGaussianProductTilt AMinus s cMinus))) := by
  exact tendsto_affineTiltedHardCutoffPositiveSignMass
    standardGaussianProductTilt standardGaussianProductTilt 1 1
    continuous_standardGaussianProductTilt.aestronglyMeasurable
    continuous_standardGaussianProductTilt.aestronglyMeasurable
    (by norm_num) (by norm_num)
    abs_standardGaussianProductTilt_le_one abs_standardGaussianProductTilt_le_one
    APlus AMinus hs hdetPlus hdetMinus cPlus cMinus
    (standardGaussianProductTiltedMass_pos APlus hs hdetPlus cPlus)
    (standardGaussianProductTiltedMass_pos AMinus hs hdetMinus cMinus)

/-- The same hard-cutoff convergence for the normalized literal
finite-coordinate `N(0,1)` product-prior density. -/
theorem tendsto_standardGaussianCoordinatePriorDensity_hardCutoffPositiveSignMass {q : ℕ}
    (APlus AMinus : Matrix (Fin q) (Fin q) ℝ) {s : ℝ}
    (hs : 0 < s) (hdetPlus : APlus.det ≠ 0) (hdetMinus : AMinus.det ≠ 0)
    (cPlus cMinus : EuclideanSpace ℝ (Fin q)) :
    Tendsto (fun N => cutoffPositiveSignMass
      (affinePrecisionTiltedMass standardGaussianCoordinatePriorDensity APlus s cPlus)
      (affinePrecisionTiltedMass standardGaussianCoordinatePriorDensity AMinus s cMinus)
      (- affinePrecisionTiltedCutoffRemainder standardGaussianCoordinatePriorDensity APlus s cPlus N)
      (- affinePrecisionTiltedCutoffRemainder standardGaussianCoordinatePriorDensity AMinus s cMinus N))
      atTop
      (𝓝 (positiveSignMass
        (affinePrecisionTiltedMass standardGaussianCoordinatePriorDensity APlus s cPlus)
        (affinePrecisionTiltedMass standardGaussianCoordinatePriorDensity AMinus s cMinus))) := by
  exact tendsto_affineTiltedHardCutoffPositiveSignMass
    standardGaussianCoordinatePriorDensity standardGaussianCoordinatePriorDensity
    (standardGaussianCoordinatePriorBound q) (standardGaussianCoordinatePriorBound q)
    continuous_standardGaussianCoordinatePriorDensity.aestronglyMeasurable
    continuous_standardGaussianCoordinatePriorDensity.aestronglyMeasurable
    (standardGaussianCoordinatePriorBound_nonneg q) (standardGaussianCoordinatePriorBound_nonneg q)
    abs_standardGaussianCoordinatePriorDensity_le_bound
    abs_standardGaussianCoordinatePriorDensity_le_bound
    APlus AMinus hs hdetPlus hdetMinus cPlus cMinus
    (standardGaussianCoordinatePriorDensityTiltedMass_pos APlus hs hdetPlus cPlus)
    (standardGaussianCoordinatePriorDensityTiltedMass_pos AMinus hs hdetMinus cMinus)

end
end VPSP.R7AffineFixedMatrixStandardGaussianProductTilt

#print axioms VPSP.R7AffineFixedMatrixStandardGaussianProductTilt.tendsto_standardGaussianProductTilt_cutoffRemainder_zero
#print axioms VPSP.R7AffineFixedMatrixStandardGaussianProductTilt.standardGaussianProductTiltedMass_le_unweighted
#print axioms VPSP.R7AffineFixedMatrixStandardGaussianProductTilt.standardGaussianProductTiltedMass_pos
#print axioms VPSP.R7AffineFixedMatrixStandardGaussianProductTilt.tendsto_standardGaussianProductTilt_hardCutoffPositiveSignMass
#print axioms VPSP.R7AffineFixedMatrixStandardGaussianProductTilt.tendsto_standardGaussianCoordinatePriorDensity_cutoffRemainder_zero
#print axioms VPSP.R7AffineFixedMatrixStandardGaussianProductTilt.standardGaussianCoordinatePriorDensityTiltedMass_pos
#print axioms VPSP.R7AffineFixedMatrixStandardGaussianProductTilt.tendsto_standardGaussianCoordinatePriorDensity_hardCutoffPositiveSignMass
