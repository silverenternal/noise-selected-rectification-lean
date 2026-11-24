import Research.NoiseSelectedRectification.R7AffineMatrixPrecisionGaussianProbability
import Research.NoiseSelectedRectification.R7BranchFixedMatrixPolynomialPhaseLeanAtoms

/-!
# Affine Gaussian bridge for the branch-fixed-matrix phase law

For the fixed two-branch polynomial-phase family, the branch coefficient is
not an independent algebraic input: it is the exact fibre mass of the affine
normal Gaussian.  This module identifies that mass with the inverse absolute
determinant and consequently connects the analytic normal-coordinate kernel
to the branch-weight algebra.  It does not formalize the one-dimensional
cutoff asymptotics, an `x`-dependent matrix field, singular branches, or the
full nonlinear phase theorem.
-/

namespace VPSP.R7AffineBranchFixedMatrixPhaseBridge

open Matrix MeasureTheory
open VPSP.P2LinearNormalGaussianMass
open VPSP.R7MatrixGaussianKernelReduction
open VPSP.R7SquareMatrixGaussianIntegral
open VPSP.R7SquareMatrixPrecisionGaussianIntegral
open VPSP.R7AffineMatrixPrecisionGaussianProbability
open VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms

noncomputable section

/-- The unnormalised affine normal-coordinate kernel on one fixed branch. -/
def affinePrecisionKernel {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) (s : ℝ)
    (c x : EuclideanSpace ℝ (Fin q)) : ℝ :=
  Real.exp (-(s * gramEnergy A (WithLp.ofLp (x - c))) / 2)

/-- The branch coefficient occurring after exact integration of a fixed
invertible normal matrix. -/
def inverseDeterminantWeight {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) : ℝ := |A.det|⁻¹

/-- The part of the Gaussian normalizer common to all fixed branches at the
same precision and codimension. -/
def commonPrecisionNormalizer (q : ℕ) (s : ℝ) : ℝ :=
  (2 * Real.pi) ^ ((q : ℝ) / 2) / (Real.sqrt s) ^ q

theorem inverseDeterminantWeight_pos {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) (hdet : A.det ≠ 0) :
    0 < inverseDeterminantWeight A := by
  unfold inverseDeterminantWeight
  positivity

/-- For nondegenerate branches, equal inverse-determinant weights are
exactly equal absolute determinants. -/
theorem inverseDeterminantWeight_eq_iff_abs_det_eq {q : ℕ}
    (A B : Matrix (Fin q) (Fin q) ℝ) :
    inverseDeterminantWeight A = inverseDeterminantWeight B ↔
      |A.det| = |B.det| := by
  unfold inverseDeterminantWeight
  constructor
  · intro h
    have hinv := congrArg Inv.inv h
    simpa using hinv
  · intro h
    rw [h]

/-- Exact affine fibre mass.  The centre may depend on the branch, but it
has no effect on the inverse-determinant coefficient. -/
theorem integral_affinePrecisionKernel_eq_commonNormalizer_mul_inverseDeterminantWeight
    {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ}
    (hs : 0 < s) (hdet : A.det ≠ 0) (c : EuclideanSpace ℝ (Fin q)) :
    (∫ x : EuclideanSpace ℝ (Fin q), affinePrecisionKernel A s c x) =
      commonPrecisionNormalizer q s * inverseDeterminantWeight A := by
  let g : EuclideanSpace ℝ (Fin q) → ℝ :=
    fun x => Real.exp (-(s * gramEnergy A (WithLp.ofLp x)) / 2)
  have htranslate :=
    (measurePreserving_add_left volume (-c)).integral_comp
      (Homeomorph.addLeft (-c)).measurableEmbedding g
  have htranslate' :
      (∫ x : EuclideanSpace ℝ (Fin q), affinePrecisionKernel A s c x) =
        ∫ y : EuclideanSpace ℝ (Fin q), g y := by
    simpa [affinePrecisionKernel, g, Function.comp_def,
      sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using htranslate
  rw [htranslate', integral_exp_neg_precision_half_gramEnergy_euclidean A hs hdet]
  unfold commonPrecisionNormalizer inverseDeterminantWeight
  rw [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

/-- The quotient of the two exact affine fibre masses is exactly the positive
branch probability used by the branch-fixed-matrix polynomial-phase law. -/
theorem affineKernel_positive_branch_mass_ratio_eq_positiveSignMass
    {q : ℕ} (APlus AMinus : Matrix (Fin q) (Fin q) ℝ) {s : ℝ}
    (hs : 0 < s) (hdetPlus : APlus.det ≠ 0) (hdetMinus : AMinus.det ≠ 0)
    (cPlus cMinus : EuclideanSpace ℝ (Fin q)) :
    (∫ x : EuclideanSpace ℝ (Fin q), affinePrecisionKernel APlus s cPlus x) /
        ((∫ x : EuclideanSpace ℝ (Fin q), affinePrecisionKernel APlus s cPlus x) +
          (∫ x : EuclideanSpace ℝ (Fin q), affinePrecisionKernel AMinus s cMinus x)) =
      positiveSignMass (inverseDeterminantWeight APlus)
        (inverseDeterminantWeight AMinus) := by
  rw [integral_affinePrecisionKernel_eq_commonNormalizer_mul_inverseDeterminantWeight
      APlus hs hdetPlus cPlus,
    integral_affinePrecisionKernel_eq_commonNormalizer_mul_inverseDeterminantWeight
      AMinus hs hdetMinus cMinus]
  have hcommon : 0 < commonPrecisionNormalizer q s := by
    unfold commonPrecisionNormalizer
    exact div_pos (Real.rpow_pos_of_pos (mul_pos (by norm_num) Real.pi_pos) _)
      (pow_pos (Real.sqrt_pos.2 hs) _)
  have hplus : 0 < inverseDeterminantWeight APlus :=
    inverseDeterminantWeight_pos APlus hdetPlus
  have hminus : 0 < inverseDeterminantWeight AMinus :=
    inverseDeterminantWeight_pos AMinus hdetMinus
  unfold positiveSignMass
  field_simp [ne_of_gt hcommon, ne_of_gt (add_pos hplus hminus)]

/-- A two-branch affine Gaussian is fair precisely when the two fixed
normal matrices have equal absolute determinants. -/
theorem affineKernel_positive_branch_mass_ratio_eq_half_iff_abs_det_eq
    {q : ℕ} (APlus AMinus : Matrix (Fin q) (Fin q) ℝ) {s : ℝ}
    (hs : 0 < s) (hdetPlus : APlus.det ≠ 0) (hdetMinus : AMinus.det ≠ 0)
    (cPlus cMinus : EuclideanSpace ℝ (Fin q)) :
    (∫ x : EuclideanSpace ℝ (Fin q), affinePrecisionKernel APlus s cPlus x) /
        ((∫ x : EuclideanSpace ℝ (Fin q), affinePrecisionKernel APlus s cPlus x) +
          (∫ x : EuclideanSpace ℝ (Fin q), affinePrecisionKernel AMinus s cMinus x)) =
        1 / 2 ↔ |APlus.det| = |AMinus.det| := by
  rw [affineKernel_positive_branch_mass_ratio_eq_positiveSignMass
      APlus AMinus hs hdetPlus hdetMinus cPlus cMinus,
    fair_sign_iff_equal_weights
      (inverseDeterminantWeight_pos APlus hdetPlus)
      (inverseDeterminantWeight_pos AMinus hdetMinus),
    inverseDeterminantWeight_eq_iff_abs_det_eq APlus AMinus]

/-- The three-branch extension of the analytic mass ratio.  For three fixed
normal matrices with non-vanishing determinant, the three affine fibre
masses, when normalised by their common sum, give the three-branch
probability triple exactly.  This is the natural follow-up to
`affineKernel_positive_branch_mass_ratio_eq_positiveSignMass`. -/
theorem affineKernel_three_branch_mass_ratios
    {q : ℕ} (A0 A1 A2 : Matrix (Fin q) (Fin q) ℝ) {s : ℝ}
    (hs : 0 < s) (hdet0 : A0.det ≠ 0) (hdet1 : A1.det ≠ 0) (hdet2 : A2.det ≠ 0)
    (c0 c1 c2 : EuclideanSpace ℝ (Fin q)) :
    let w0 := inverseDeterminantWeight A0
    let w1 := inverseDeterminantWeight A1
    let w2 := inverseDeterminantWeight A2
    let m0 := (∫ x, affinePrecisionKernel A0 s c0 x)
    let m1 := (∫ x, affinePrecisionKernel A1 s c1 x)
    let m2 := (∫ x, affinePrecisionKernel A2 s c2 x)
    threeBranchMass w0 w1 w2 0 =
      m0 / (m0 + m1 + m2) ∧
      threeBranchMass w0 w1 w2 1 =
      m1 / (m0 + m1 + m2) ∧
      threeBranchMass w0 w1 w2 2 =
      m2 / (m0 + m1 + m2) := by
  intro w0 w1 w2 m0 m1 m2
  have hm0 : m0 = commonPrecisionNormalizer q s * w0 :=
    integral_affinePrecisionKernel_eq_commonNormalizer_mul_inverseDeterminantWeight
      A0 hs hdet0 c0
  have hm1 : m1 = commonPrecisionNormalizer q s * w1 :=
    integral_affinePrecisionKernel_eq_commonNormalizer_mul_inverseDeterminantWeight
      A1 hs hdet1 c1
  have hm2 : m2 = commonPrecisionNormalizer q s * w2 :=
    integral_affinePrecisionKernel_eq_commonNormalizer_mul_inverseDeterminantWeight
      A2 hs hdet2 c2
  have hcommon : 0 < commonPrecisionNormalizer q s := by
    unfold commonPrecisionNormalizer
    exact div_pos (Real.rpow_pos_of_pos (mul_pos (by norm_num) Real.pi_pos) _)
      (pow_pos (Real.sqrt_pos.2 hs) _)
  have hcommon_ne : commonPrecisionNormalizer q s ≠ 0 := ne_of_gt hcommon
  refine ⟨?_, ?_, ?_⟩
  · rw [threeBranchMass, hm0, hm1, hm2]
    field_simp [hcommon_ne]
  · rw [threeBranchMass, hm0, hm1, hm2]
    field_simp [hcommon_ne]
  · rw [threeBranchMass, hm0, hm1, hm2]
    field_simp [hcommon_ne]

/-- The three-branch analogue of `affineKernel_branch_mass_ratios_sum_one`.  The
three normalised fibre masses sum to one, mirroring the abstract three-branch
algebra of `threeBranchMass_sum_one`. -/
theorem affineKernel_three_branch_mass_ratios_sum_one
    {q : ℕ} (A0 A1 A2 : Matrix (Fin q) (Fin q) ℝ) {s : ℝ}
    (hs : 0 < s) (hdet0 : A0.det ≠ 0) (hdet1 : A1.det ≠ 0) (hdet2 : A2.det ≠ 0)
    (c0 c1 c2 : EuclideanSpace ℝ (Fin q)) :
    let m0 := (∫ x, affinePrecisionKernel A0 s c0 x)
    let m1 := (∫ x, affinePrecisionKernel A1 s c1 x)
    let m2 := (∫ x, affinePrecisionKernel A2 s c2 x)
    m0 / (m0 + m1 + m2) + m1 / (m0 + m1 + m2) + m2 / (m0 + m1 + m2) = 1 := by
  intro m0 m1 m2
  have hm0 : m0 = commonPrecisionNormalizer q s * inverseDeterminantWeight A0 :=
    integral_affinePrecisionKernel_eq_commonNormalizer_mul_inverseDeterminantWeight
      A0 hs hdet0 c0
  have hm1 : m1 = commonPrecisionNormalizer q s * inverseDeterminantWeight A1 :=
    integral_affinePrecisionKernel_eq_commonNormalizer_mul_inverseDeterminantWeight
      A1 hs hdet1 c1
  have hm2 : m2 = commonPrecisionNormalizer q s * inverseDeterminantWeight A2 :=
    integral_affinePrecisionKernel_eq_commonNormalizer_mul_inverseDeterminantWeight
      A2 hs hdet2 c2
  rw [hm0, hm1, hm2]
  have hcommon : 0 < commonPrecisionNormalizer q s := by
    unfold commonPrecisionNormalizer
    exact div_pos (Real.rpow_pos_of_pos (mul_pos (by norm_num) Real.pi_pos) _)
      (pow_pos (Real.sqrt_pos.2 hs) _)
  have hcommon_ne : commonPrecisionNormalizer q s ≠ 0 := ne_of_gt hcommon
  have hwsum_pos : 0 < inverseDeterminantWeight A0 + inverseDeterminantWeight A1 +
      inverseDeterminantWeight A2 := by
    have hw0 := inverseDeterminantWeight_pos A0 hdet0
    have hw1 := inverseDeterminantWeight_pos A1 hdet1
    have hw2 := inverseDeterminantWeight_pos A2 hdet2
    exact add_pos (add_pos hw0 hw1) hw2
  have hwsum_ne : inverseDeterminantWeight A0 + inverseDeterminantWeight A1 +
      inverseDeterminantWeight A2 ≠ 0 := ne_of_gt hwsum_pos
  have hcancel : (commonPrecisionNormalizer q s * inverseDeterminantWeight A0 +
      commonPrecisionNormalizer q s * inverseDeterminantWeight A1 +
      commonPrecisionNormalizer q s * inverseDeterminantWeight A2) =
      commonPrecisionNormalizer q s *
        (inverseDeterminantWeight A0 + inverseDeterminantWeight A1 +
          inverseDeterminantWeight A2) := by ring
  rw [← add_div, ← add_div, hcancel, ← mul_div]
  field_simp [hcommon_ne, hwsum_ne]

/-- The two affine branch mass ratios add to one.  This is the analytic
normal-coordinate realization of the finite branch algebra. -/
theorem affineKernel_branch_mass_ratios_sum_one
    {q : ℕ} (APlus AMinus : Matrix (Fin q) (Fin q) ℝ) {s : ℝ}
    (hs : 0 < s) (hdetPlus : APlus.det ≠ 0) (hdetMinus : AMinus.det ≠ 0)
    (cPlus cMinus : EuclideanSpace ℝ (Fin q)) :
    (∫ x : EuclideanSpace ℝ (Fin q), affinePrecisionKernel APlus s cPlus x) /
        ((∫ x : EuclideanSpace ℝ (Fin q), affinePrecisionKernel APlus s cPlus x) +
          (∫ x : EuclideanSpace ℝ (Fin q), affinePrecisionKernel AMinus s cMinus x)) +
    (∫ x : EuclideanSpace ℝ (Fin q), affinePrecisionKernel AMinus s cMinus x) /
        ((∫ x : EuclideanSpace ℝ (Fin q), affinePrecisionKernel APlus s cPlus x) +
          (∫ x : EuclideanSpace ℝ (Fin q), affinePrecisionKernel AMinus s cMinus x)) = 1 := by
  rw [affineKernel_positive_branch_mass_ratio_eq_positiveSignMass
      APlus AMinus hs hdetPlus hdetMinus cPlus cMinus]
  rw [integral_affinePrecisionKernel_eq_commonNormalizer_mul_inverseDeterminantWeight
      APlus hs hdetPlus cPlus,
    integral_affinePrecisionKernel_eq_commonNormalizer_mul_inverseDeterminantWeight
      AMinus hs hdetMinus cMinus]
  have hcommon : 0 < commonPrecisionNormalizer q s := by
    unfold commonPrecisionNormalizer
    exact div_pos (Real.rpow_pos_of_pos (mul_pos (by norm_num) Real.pi_pos) _)
      (pow_pos (Real.sqrt_pos.2 hs) _)
  have hplus : 0 < inverseDeterminantWeight APlus :=
    inverseDeterminantWeight_pos APlus hdetPlus
  have hminus : 0 < inverseDeterminantWeight AMinus :=
    inverseDeterminantWeight_pos AMinus hdetMinus
  have hneg :
      (commonPrecisionNormalizer q s * inverseDeterminantWeight AMinus) /
          (commonPrecisionNormalizer q s * inverseDeterminantWeight APlus +
            commonPrecisionNormalizer q s * inverseDeterminantWeight AMinus) =
        negativeSignMass (inverseDeterminantWeight APlus)
          (inverseDeterminantWeight AMinus) := by
    unfold negativeSignMass
    field_simp [ne_of_gt hcommon, ne_of_gt (add_pos hplus hminus)]
  rw [hneg]
  exact branch_weight_sum_one hplus hminus

end

end VPSP.R7AffineBranchFixedMatrixPhaseBridge

#print axioms VPSP.R7AffineBranchFixedMatrixPhaseBridge.inverseDeterminantWeight_eq_iff_abs_det_eq
#print axioms VPSP.R7AffineBranchFixedMatrixPhaseBridge.integral_affinePrecisionKernel_eq_commonNormalizer_mul_inverseDeterminantWeight
#print axioms VPSP.R7AffineBranchFixedMatrixPhaseBridge.affineKernel_positive_branch_mass_ratio_eq_positiveSignMass
#print axioms VPSP.R7AffineBranchFixedMatrixPhaseBridge.affineKernel_positive_branch_mass_ratio_eq_half_iff_abs_det_eq
#print axioms VPSP.R7AffineBranchFixedMatrixPhaseBridge.affineKernel_branch_mass_ratios_sum_one
#print axioms VPSP.R7AffineBranchFixedMatrixPhaseBridge.affineKernel_three_branch_mass_ratios
#print axioms VPSP.R7AffineBranchFixedMatrixPhaseBridge.affineKernel_three_branch_mass_ratios_sum_one
