import Research.NoiseSelectedRectification.R7AffineFixedMatrixGaussianCutoffTail

/-!
# Bounded multiplicative tilts of fixed affine R7 Gaussian cutoff tails

A measurable tilt bounded in absolute value preserves integrability and the
literal hard-cutoff tail limit of a fixed affine Gaussian fibre.  For two
branches the limiting sign law is therefore the ratio of the *weighted*
branch masses.  It is not, in general, the inverse-determinant law: that law
is recovered only when the two weighted masses have the corresponding common
multiplicative factor.

This is finite-dimensional fixed-matrix analysis.  It does not prove that a
product prior supplies a bounded tilt, nor does it identify arbitrary tilted
masses in a nonlinear phase model.
-/

namespace VPSP.R7AffineFixedMatrixBoundedTiltCutoffTail

open Filter Topology MeasureTheory Set Matrix
open VPSP.R7AffineFixedMatrixGaussianCutoffTail
open VPSP.R7AffineBranchFixedMatrixPhaseBridge
open VPSP.R7FixedBranchCutoffStability
open VPSP.P2LinearNormalGaussianMass
open VPSP.R7MatrixGaussianKernelReduction
open VPSP.R7SquareMatrixPrecisionGaussianIntegral
open VPSP.R7SquareMatrixGaussianIntegral
open VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms

noncomputable section

/-- A measurable multiplicative tilt of one affine Gaussian normal fibre. -/
def affinePrecisionTiltedKernel {q : ℕ}
    (w : EuclideanSpace ℝ (Fin q) → ℝ)
    (A : Matrix (Fin q) (Fin q) ℝ) (s : ℝ)
    (c x : EuclideanSpace ℝ (Fin q)) : ℝ :=
  w x * affinePrecisionKernel A s c x

/-- Literal tilted mass outside the hard Euclidean cutoff. -/
def affinePrecisionTiltedCutoffRemainder {q : ℕ}
    (w : EuclideanSpace ℝ (Fin q) → ℝ)
    (A : Matrix (Fin q) (Fin q) ℝ) (s : ℝ)
    (c : EuclideanSpace ℝ (Fin q)) (N : ℕ) : ℝ :=
  ∫ x in {x | (N : ℝ) ≤ ‖x - c‖}, affinePrecisionTiltedKernel w A s c x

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

/-- A bounded measurable tilt preserves integrability, with a pointwise
absolute-value domination by `B` times the original Gaussian. -/
theorem integrable_affinePrecisionTiltedKernel {q : ℕ}
    (w : EuclideanSpace ℝ (Fin q) → ℝ) (B : ℝ)
    (hw : AEStronglyMeasurable w) (_hB : 0 ≤ B)
    (hbound : ∀ x, |w x| ≤ B)
    (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ} (hs : 0 < s) (hdet : A.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) :
    Integrable (affinePrecisionTiltedKernel w A s c) := by
  have hk := integrable_affinePrecisionKernel A hs hdet c
  apply hk.const_mul B |>.mono'
  · exact hw.mul hk.aestronglyMeasurable
  filter_upwards with x
  change ‖w x * affinePrecisionKernel A s c x‖ ≤ B * affinePrecisionKernel A s c x
  have hk_nonneg : 0 ≤ affinePrecisionKernel A s c x := by
    unfold affinePrecisionKernel
    exact le_of_lt (Real.exp_pos _)
  rw [norm_mul, Real.norm_eq_abs]
  calc
    |w x| * ‖affinePrecisionKernel A s c x‖ ≤ B * ‖affinePrecisionKernel A s c x‖ :=
      mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)
    _ = B * affinePrecisionKernel A s c x := by rw [Real.norm_eq_abs, abs_of_nonneg hk_nonneg]

private theorem iInter_norm_sub_ge_nat_eq_empty {q : ℕ}
    (c : EuclideanSpace ℝ (Fin q)) :
    (⋂ N : ℕ, {x | (N : ℝ) ≤ ‖x - c‖}) = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  rintro ⟨x, hx⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x - c‖
  have hmem : (N : ℝ) ≤ ‖x - c‖ := mem_iInter.1 hx N
  exact (not_le_of_gt (by exact_mod_cast hN)) hmem

/-- The literal hard-cutoff tail of every bounded measurable affine-Gaussian
multiplicative tilt tends to zero. -/
theorem tendsto_affinePrecisionTiltedCutoffRemainder_zero {q : ℕ}
    (w : EuclideanSpace ℝ (Fin q) → ℝ) (B : ℝ)
    (hw : AEStronglyMeasurable w) (hB : 0 ≤ B)
    (hbound : ∀ x, |w x| ≤ B)
    (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ} (hs : 0 < s) (hdet : A.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) :
    Tendsto (affinePrecisionTiltedCutoffRemainder w A s c) atTop (𝓝 0) := by
  let S : ℕ → Set (EuclideanSpace ℝ (Fin q)) :=
    fun N => {x | (N : ℝ) ≤ ‖x - c‖}
  have hmeas : ∀ N, MeasurableSet (S N) := by
    intro N
    exact measurableSet_le measurable_const (continuous_id.sub continuous_const).norm.measurable
  have hanti : Antitone S := by
    intro i j hij x hx
    change (i : ℝ) ≤ ‖x - c‖
    exact le_trans (by exact_mod_cast hij) hx
  have hkernel : Integrable (affinePrecisionTiltedKernel w A s c) :=
    integrable_affinePrecisionTiltedKernel w B hw hB hbound A hs hdet c
  have htail := tendsto_setIntegral_of_antitone (f := affinePrecisionTiltedKernel w A s c)
    hmeas hanti ⟨0, hkernel.integrableOn⟩
  unfold affinePrecisionTiltedCutoffRemainder
  simpa [S, iInter_norm_sub_ge_nat_eq_empty c] using htail

/-- Continuous bounded tilts are a directly usable special case of the
measurable tail theorem. -/
theorem tendsto_affinePrecisionContinuousTiltedCutoffRemainder_zero {q : ℕ}
    (w : EuclideanSpace ℝ (Fin q) → ℝ) (B : ℝ)
    (hw : Continuous w) (hB : 0 ≤ B)
    (hbound : ∀ x, |w x| ≤ B)
    (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ} (hs : 0 < s) (hdet : A.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) :
    Tendsto (affinePrecisionTiltedCutoffRemainder w A s c) atTop (𝓝 0) := by
  exact tendsto_affinePrecisionTiltedCutoffRemainder_zero w B
    hw.aestronglyMeasurable hB hbound A hs hdet c

/-- The exact mass of a tilted branch.  It replaces the bare determinant
weight unless further hypotheses evaluate this integral. -/
def affinePrecisionTiltedMass {q : ℕ}
    (w : EuclideanSpace ℝ (Fin q) → ℝ)
    (A : Matrix (Fin q) (Fin q) ℝ) (s : ℝ)
    (c : EuclideanSpace ℝ (Fin q)) : ℝ :=
  ∫ x, affinePrecisionTiltedKernel w A s c x

/-- A nonnegative tilt bounded by `B` has weighted fibre mass at most `B`
times the exact unweighted affine fibre mass.  This supplies the finite
integrability budget required before normalizing a tilted branch law. -/
theorem affinePrecisionTiltedMass_le_bound {q : ℕ}
    (w : EuclideanSpace ℝ (Fin q) → ℝ) (B : ℝ)
    (hw : AEStronglyMeasurable w) (hB : 0 ≤ B)
    (hbound : ∀ x, w x ≤ B) (hw_nonneg : ∀ x, 0 ≤ w x)
    (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ} (hs : 0 < s) (hdet : A.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) :
    affinePrecisionTiltedMass w A s c ≤
      B * (commonPrecisionNormalizer q s * inverseDeterminantWeight A) := by
  have hk := integrable_affinePrecisionKernel A hs hdet c
  have htilt : Integrable (affinePrecisionTiltedKernel w A s c) :=
    integrable_affinePrecisionTiltedKernel w B hw hB
      (fun x => by simpa [abs_of_nonneg (hw_nonneg x)] using hbound x) A hs hdet c
  have hmul : Integrable (fun x => B * affinePrecisionKernel A s c x) :=
    hk.const_mul B
  have hpoint : affinePrecisionTiltedKernel w A s c ≤ fun x => B * affinePrecisionKernel A s c x := by
    intro x
    unfold affinePrecisionTiltedKernel
    exact mul_le_mul_of_nonneg_right (hbound x) (le_of_lt (Real.exp_pos _))
  unfold affinePrecisionTiltedMass
  calc
    ∫ x, affinePrecisionTiltedKernel w A s c x ≤ ∫ x, B * affinePrecisionKernel A s c x :=
      integral_mono htilt hmul hpoint
    _ = B * (∫ x, affinePrecisionKernel A s c x) := by rw [integral_const_mul]
    _ = B * (commonPrecisionNormalizer q s * inverseDeterminantWeight A) := by
      rw [integral_affinePrecisionKernel_eq_commonNormalizer_mul_inverseDeterminantWeight A hs hdet c]

/-- Positive bounded tilts have nonnegative exact mass. -/
theorem affinePrecisionTiltedMass_nonneg {q : ℕ}
    (w : EuclideanSpace ℝ (Fin q) → ℝ)
    (hw_nonneg : ∀ x, 0 ≤ w x)
    (A : Matrix (Fin q) (Fin q) ℝ) (s : ℝ)
    (c : EuclideanSpace ℝ (Fin q)) :
    0 ≤ affinePrecisionTiltedMass w A s c := by
  unfold affinePrecisionTiltedMass affinePrecisionTiltedKernel
  apply integral_nonneg
  intro x
  exact mul_nonneg (hw_nonneg x) (le_of_lt (Real.exp_pos _))

/-- The cutoff sign law for two tilted branches converges to the ratio of
weighted branch masses.  Thus a product tilt generally changes the sign law;
the determinant-only law needs an additional mass-identification theorem. -/
theorem tendsto_affineTiltedHardCutoffPositiveSignMass {q : ℕ}
    (wPlus wMinus : EuclideanSpace ℝ (Fin q) → ℝ) (BPlus BMinus : ℝ)
    (hwPlus : AEStronglyMeasurable wPlus) (hwMinus : AEStronglyMeasurable wMinus)
    (hBPlus : 0 ≤ BPlus) (hBMinus : 0 ≤ BMinus)
    (hboundPlus : ∀ x, |wPlus x| ≤ BPlus) (hboundMinus : ∀ x, |wMinus x| ≤ BMinus)
    (APlus AMinus : Matrix (Fin q) (Fin q) ℝ) {s : ℝ}
    (hs : 0 < s) (hdetPlus : APlus.det ≠ 0) (hdetMinus : AMinus.det ≠ 0)
    (cPlus cMinus : EuclideanSpace ℝ (Fin q))
    (hmassPlus : 0 < affinePrecisionTiltedMass wPlus APlus s cPlus)
    (hmassMinus : 0 < affinePrecisionTiltedMass wMinus AMinus s cMinus) :
    Tendsto (fun N => cutoffPositiveSignMass
      (affinePrecisionTiltedMass wPlus APlus s cPlus)
      (affinePrecisionTiltedMass wMinus AMinus s cMinus)
      (- affinePrecisionTiltedCutoffRemainder wPlus APlus s cPlus N)
      (- affinePrecisionTiltedCutoffRemainder wMinus AMinus s cMinus N))
      atTop
      (𝓝 (positiveSignMass (affinePrecisionTiltedMass wPlus APlus s cPlus)
        (affinePrecisionTiltedMass wMinus AMinus s cMinus))) := by
  apply tendsto_cutoffPositiveSignMass_of_tendsto_remainders_zero hmassPlus hmassMinus
  · simpa using (tendsto_affinePrecisionTiltedCutoffRemainder_zero
      wPlus BPlus hwPlus hBPlus hboundPlus APlus hs hdetPlus cPlus).neg
  · simpa using (tendsto_affinePrecisionTiltedCutoffRemainder_zero
      wMinus BMinus hwMinus hBMinus hboundMinus AMinus hs hdetMinus cMinus).neg

/-- A common positive multiplicative evaluation of both tilted masses
recovers the determinant-only branch law.  Without these hypotheses, the
preceding weighted-mass theorem is the valid sign law. -/
theorem positiveSignMass_tiltedMass_eq_inverseDeterminantWeight
    {q : ℕ} (wPlus wMinus : EuclideanSpace ℝ (Fin q) → ℝ)
    (APlus AMinus : Matrix (Fin q) (Fin q) ℝ) (s κ : ℝ)
    (cPlus cMinus : EuclideanSpace ℝ (Fin q)) (hκ : κ ≠ 0)
    (hPlus : affinePrecisionTiltedMass wPlus APlus s cPlus =
      κ * inverseDeterminantWeight APlus)
    (hMinus : affinePrecisionTiltedMass wMinus AMinus s cMinus =
      κ * inverseDeterminantWeight AMinus) :
    positiveSignMass (affinePrecisionTiltedMass wPlus APlus s cPlus)
      (affinePrecisionTiltedMass wMinus AMinus s cMinus) =
      positiveSignMass (inverseDeterminantWeight APlus) (inverseDeterminantWeight AMinus) := by
  rw [hPlus, hMinus]
  unfold positiveSignMass
  field_simp [hκ]

end
end VPSP.R7AffineFixedMatrixBoundedTiltCutoffTail

#print axioms VPSP.R7AffineFixedMatrixBoundedTiltCutoffTail.integrable_affinePrecisionTiltedKernel
#print axioms VPSP.R7AffineFixedMatrixBoundedTiltCutoffTail.tendsto_affinePrecisionTiltedCutoffRemainder_zero
#print axioms VPSP.R7AffineFixedMatrixBoundedTiltCutoffTail.affinePrecisionTiltedMass_le_bound
#print axioms VPSP.R7AffineFixedMatrixBoundedTiltCutoffTail.positiveSignMass_tiltedMass_eq_inverseDeterminantWeight
#print axioms VPSP.R7AffineFixedMatrixBoundedTiltCutoffTail.tendsto_affineTiltedHardCutoffPositiveSignMass
