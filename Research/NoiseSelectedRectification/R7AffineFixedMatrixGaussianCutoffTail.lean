import Research.NoiseSelectedRectification.R7FixedBranchCutoffStability

/-!
# Genuine hard-cutoff tails for fixed affine R7 Gaussian fibres

For a fixed positive-precision, nondegenerate affine matrix Gaussian, this
file proves that the literal integral outside the expanding Euclidean ball
about its centre tends to zero.  It then feeds those literal branch remainders
into the already checked two-branch cutoff-stability theorem.

The result concerns fixed matrices and fixed positive precision only.  It does
not establish a cutoff theorem for a nonlinear or `x`-dependent phase.
-/

namespace VPSP.R7AffineFixedMatrixGaussianCutoffTail

open Filter Topology MeasureTheory Set Matrix
open VPSP.R7AffineBranchFixedMatrixPhaseBridge
open VPSP.R7AffineMatrixPrecisionGaussianProbability
open VPSP.R7FixedBranchCutoffStability
open VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms
open VPSP.P2LinearNormalGaussianMass
open VPSP.R7MatrixGaussianKernelReduction
open VPSP.R7SquareMatrixPrecisionGaussianIntegral
open VPSP.R7SquareMatrixGaussianIntegral

noncomputable section

/-- The literal hard-cutoff remainder of one affine normal-coordinate
Gaussian fibre. -/
def affinePrecisionCutoffRemainder {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) (s : ℝ)
    (c : EuclideanSpace ℝ (Fin q)) (N : ℕ) : ℝ :=
  ∫ x in {x | (N : ℝ) ≤ ‖x - c‖}, affinePrecisionKernel A s c x

/-- The literal retained mass inside the hard radius cutoff.  The strict ball
is precisely the complement of the `≥ N` tail used above. -/
def affinePrecisionHardCutoffMass {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) (s : ℝ)
    (c : EuclideanSpace ℝ (Fin q)) (N : ℕ) : ℝ :=
  ∫ x in {x | ‖x - c‖ < (N : ℝ)}, affinePrecisionKernel A s c x

private theorem integrable_affinePrecisionKernel {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ} (hs : 0 < s) (hdet : A.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) : Integrable (affinePrecisionKernel A s c) := by
  let g : EuclideanSpace ℝ (Fin q) → ℝ :=
    fun x => Real.exp (-(s * gramEnergy A (WithLp.ofLp x)) / 2)
  have hg : Integrable g := by
    have h := integrable_gaussian_injective (Real.sqrt s • euclideanMatrixMap A)
      (sqrt_smul_euclideanMatrixMap_injective hs hdet)
    convert h using 1
    ext x
    rw [norm_sq_sqrt_smul_euclideanMatrixMap_eq_precision_gramEnergy A hs]
  have hpres := measurePreserving_add_left volume (-c)
  have hcomp : Integrable (g ∘ fun x : EuclideanSpace ℝ (Fin q) => -c + x) :=
    (hpres.integrable_comp hg.aestronglyMeasurable).mpr hg
  change Integrable (fun x : EuclideanSpace ℝ (Fin q) => g (x - c))
  simpa [Function.comp_def, sub_eq_add_neg, add_comm] using hcomp

/-- The retained hard-cutoff mass plus the literal outside-ball remainder is
the exact affine fibre mass. -/
theorem affinePrecisionHardCutoffMass_add_remainder_eq_integral {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ} (hs : 0 < s) (hdet : A.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) (N : ℕ) :
    affinePrecisionHardCutoffMass A s c N + affinePrecisionCutoffRemainder A s c N =
      ∫ x, affinePrecisionKernel A s c x := by
  let B : Set (EuclideanSpace ℝ (Fin q)) := {x | ‖x - c‖ < (N : ℝ)}
  have hB : MeasurableSet B :=
    measurableSet_lt (continuous_id.sub continuous_const).norm.measurable measurable_const
  have hcomp : Bᶜ = {x | (N : ℝ) ≤ ‖x - c‖} := by ext x; simp [B]
  unfold affinePrecisionHardCutoffMass affinePrecisionCutoffRemainder
  rw [← hcomp]
  exact integral_add_compl hB (integrable_affinePrecisionKernel A hs hdet c)

private theorem iInter_norm_sub_ge_nat_eq_empty {q : ℕ}
    (c : EuclideanSpace ℝ (Fin q)) :
    (⋂ N : ℕ, {x | (N : ℝ) ≤ ‖x - c‖}) = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  rintro ⟨x, hx⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x - c‖
  have hmem : (N : ℝ) ≤ ‖x - c‖ := mem_iInter.1 hx N
  exact (not_le_of_gt (by exact_mod_cast hN)) hmem

/-- The literal real integral outside a Euclidean ball centred at `c` tends
to zero as the integer cutoff radius grows. -/
theorem tendsto_affinePrecisionCutoffRemainder_zero {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ} (hs : 0 < s) (hdet : A.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) :
    Tendsto (affinePrecisionCutoffRemainder A s c) atTop (𝓝 0) := by
  let S : ℕ → Set (EuclideanSpace ℝ (Fin q)) :=
    fun N => {x | (N : ℝ) ≤ ‖x - c‖}
  have hmeas : ∀ N, MeasurableSet (S N) := by
    intro N
    exact measurableSet_le measurable_const (continuous_id.sub continuous_const).norm.measurable
  have hanti : Antitone S := by
    intro i j hij x hx
    change (i : ℝ) ≤ ‖x - c‖
    exact le_trans (by exact_mod_cast hij) hx
  have hkernel : Integrable (affinePrecisionKernel A s c) :=
    integrable_affinePrecisionKernel A hs hdet c
  have htail := tendsto_setIntegral_of_antitone (f := affinePrecisionKernel A s c)
    hmeas hanti ⟨0, hkernel.integrableOn⟩
  unfold affinePrecisionCutoffRemainder
  simpa [S, iInter_norm_sub_ge_nat_eq_empty c] using htail

/-- A two-branch hard-cutoff positive mass is obtained by subtracting the
literal affine Gaussian tails from the exact affine fibre masses. -/
def affineHardCutoffPositiveSignMass {q : ℕ}
    (APlus AMinus : Matrix (Fin q) (Fin q) ℝ) (s : ℝ)
    (cPlus cMinus : EuclideanSpace ℝ (Fin q)) (N : ℕ) : ℝ :=
  cutoffPositiveSignMass
    (∫ x, affinePrecisionKernel APlus s cPlus x)
    (∫ x, affinePrecisionKernel AMinus s cMinus x)
    (- affinePrecisionCutoffRemainder APlus s cPlus N)
    (- affinePrecisionCutoffRemainder AMinus s cMinus N)

/-- The genuine branchwise hard-cutoff remainders force convergence of the
cutoff sign mass to the exact fixed-matrix branch law. -/
theorem tendsto_affineHardCutoffPositiveSignMass_exact {q : ℕ}
    (APlus AMinus : Matrix (Fin q) (Fin q) ℝ) {s : ℝ}
    (hs : 0 < s) (hdetPlus : APlus.det ≠ 0) (hdetMinus : AMinus.det ≠ 0)
    (cPlus cMinus : EuclideanSpace ℝ (Fin q)) :
    Tendsto (affineHardCutoffPositiveSignMass APlus AMinus s cPlus cMinus)
      atTop
      (𝓝 (positiveSignMass (inverseDeterminantWeight APlus)
        (inverseDeterminantWeight AMinus))) := by
  have hp : 0 < ∫ x, affinePrecisionKernel APlus s cPlus x := by
    rw [integral_affinePrecisionKernel_eq_commonNormalizer_mul_inverseDeterminantWeight
      APlus hs hdetPlus cPlus]
    exact mul_pos
      (div_pos (Real.rpow_pos_of_pos (mul_pos (by norm_num) Real.pi_pos) _)
        (pow_pos (Real.sqrt_pos.2 hs) _))
      (inverseDeterminantWeight_pos APlus hdetPlus)
  have hm : 0 < ∫ x, affinePrecisionKernel AMinus s cMinus x := by
    rw [integral_affinePrecisionKernel_eq_commonNormalizer_mul_inverseDeterminantWeight
      AMinus hs hdetMinus cMinus]
    exact mul_pos
      (div_pos (Real.rpow_pos_of_pos (mul_pos (by norm_num) Real.pi_pos) _)
        (pow_pos (Real.sqrt_pos.2 hs) _))
      (inverseDeterminantWeight_pos AMinus hdetMinus)
  have hcut := tendsto_cutoffPositiveSignMass_of_tendsto_remainders_zero hp hm
    (fun N => - affinePrecisionCutoffRemainder APlus s cPlus N)
    (fun N => - affinePrecisionCutoffRemainder AMinus s cMinus N)
    (by simpa using (tendsto_affinePrecisionCutoffRemainder_zero APlus hs hdetPlus cPlus).neg)
    (by simpa using (tendsto_affinePrecisionCutoffRemainder_zero AMinus hs hdetMinus cMinus).neg)
  have hlim :
      positiveSignMass (∫ x, affinePrecisionKernel APlus s cPlus x)
        (∫ x, affinePrecisionKernel AMinus s cMinus x) =
      positiveSignMass (inverseDeterminantWeight APlus)
        (inverseDeterminantWeight AMinus) :=
    affineKernel_positive_branch_mass_ratio_eq_positiveSignMass
      APlus AMinus hs hdetPlus hdetMinus cPlus cMinus
  rw [hlim] at hcut
  unfold affineHardCutoffPositiveSignMass
  exact hcut


#print axioms VPSP.R7AffineFixedMatrixGaussianCutoffTail.tendsto_affinePrecisionCutoffRemainder_zero
#print axioms VPSP.R7AffineFixedMatrixGaussianCutoffTail.affinePrecisionHardCutoffMass_add_remainder_eq_integral
#print axioms VPSP.R7AffineFixedMatrixGaussianCutoffTail.tendsto_affineHardCutoffPositiveSignMass_exact
