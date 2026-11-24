import Research.NoiseSelectedRectification.R7AffineBranchFixedMatrixPhaseBridge
import Research.NoiseSelectedRectification.R7AffineFixedMatrixStandardGaussianProductTilt

/-!
# Exact fixed-matrix small-noise stability atom for R7

For the **unweighted**, fixed finite-dimensional affine Gaussian model, branch
probabilities are independent of every positive precision.  Thus they remain
constant along the concrete small-noise sequence `εₙ = (n+1)⁻¹`, whose
precision is `εₙ⁻² = (n+1)²`.

The product-prior module is imported only to make the boundary explicit:
this file proves no such invariance for a nonconstant tilt.  There its branch
law is the precision-dependent ratio of weighted masses.
-/

namespace VPSP.R7AffineFixedMatrixSmallNoiseStability

open Filter Topology MeasureTheory Matrix
open VPSP.R7AffineBranchFixedMatrixPhaseBridge
open VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms
open VPSP.R7AffineFixedMatrixStandardGaussianProductTilt

noncomputable section

/-- The exact unweighted positive-branch probability at a specified positive
precision. -/
def affineUnweightedPositiveBranchMass {q : ℕ}
    (APlus AMinus : Matrix (Fin q) (Fin q) ℝ) (s : ℝ)
    (cPlus cMinus : EuclideanSpace ℝ (Fin q)) : ℝ :=
  (∫ x : EuclideanSpace ℝ (Fin q), affinePrecisionKernel APlus s cPlus x) /
    ((∫ x : EuclideanSpace ℝ (Fin q), affinePrecisionKernel APlus s cPlus x) +
      (∫ x : EuclideanSpace ℝ (Fin q), affinePrecisionKernel AMinus s cMinus x))

/-- At any two positive precisions, the unweighted fixed-matrix branch law is
exactly identical. -/
theorem affineUnweightedPositiveBranchMass_precision_invariant {q : ℕ}
    (APlus AMinus : Matrix (Fin q) (Fin q) ℝ) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hdetPlus : APlus.det ≠ 0) (hdetMinus : AMinus.det ≠ 0)
    (cPlus cMinus : EuclideanSpace ℝ (Fin q)) :
    affineUnweightedPositiveBranchMass APlus AMinus s cPlus cMinus =
      affineUnweightedPositiveBranchMass APlus AMinus t cPlus cMinus := by
  unfold affineUnweightedPositiveBranchMass
  rw [affineKernel_positive_branch_mass_ratio_eq_positiveSignMass
      APlus AMinus hs hdetPlus hdetMinus cPlus cMinus,
    affineKernel_positive_branch_mass_ratio_eq_positiveSignMass
      APlus AMinus ht hdetPlus hdetMinus cPlus cMinus]

/-- With `εₙ = (n+1)⁻¹`, the positive precision is exactly `εₙ⁻²`.
This elementary identity fixes the parameter convention used below. -/
theorem reciprocalNoise_precision_eq (n : ℕ) :
    ((1 / ((n : ℝ) + 1))⁻¹) ^ 2 = ((n : ℝ) + 1) ^ 2 := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- The fixed-matrix unweighted branch probability has the exact small-noise
limit along `εₙ = (n+1)⁻¹`: it is already equal to the determinant sign law
at every finite `n`. -/
theorem tendsto_affineUnweightedPositiveBranchMass_reciprocalNoise {q : ℕ}
    (APlus AMinus : Matrix (Fin q) (Fin q) ℝ)
    (hdetPlus : APlus.det ≠ 0) (hdetMinus : AMinus.det ≠ 0)
    (cPlus cMinus : EuclideanSpace ℝ (Fin q)) :
    Tendsto (fun n : ℕ =>
      affineUnweightedPositiveBranchMass APlus AMinus
        (((1 / ((n : ℝ) + 1))⁻¹) ^ 2) cPlus cMinus)
      atTop
      (𝓝 (positiveSignMass (inverseDeterminantWeight APlus)
        (inverseDeterminantWeight AMinus))) := by
  have hpoint : ∀ n : ℕ,
      affineUnweightedPositiveBranchMass APlus AMinus
        (((1 / ((n : ℝ) + 1))⁻¹) ^ 2) cPlus cMinus =
        positiveSignMass (inverseDeterminantWeight APlus)
          (inverseDeterminantWeight AMinus) := by
    intro n
    unfold affineUnweightedPositiveBranchMass
    apply affineKernel_positive_branch_mass_ratio_eq_positiveSignMass
    · rw [reciprocalNoise_precision_eq]
      positivity
    · exact hdetPlus
    · exact hdetMinus
  rw [tendsto_congr' (Filter.Eventually.of_forall hpoint)]
  exact tendsto_const_nhds

/-- The reciprocal noise parameters themselves tend to zero.  Together with
` tendsto_affineUnweightedPositiveBranchMass_reciprocalNoise`, this is a
literal fixed-matrix small-noise statement, not merely a relabeling of a
fixed precision. -/
theorem tendsto_reciprocalNoise_zero :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  convert tendsto_inv_atTop_zero.comp hbase using 1
  ext n
  simp [one_div]


end
end VPSP.R7AffineFixedMatrixSmallNoiseStability

#print axioms VPSP.R7AffineFixedMatrixSmallNoiseStability.affineUnweightedPositiveBranchMass_precision_invariant
#print axioms VPSP.R7AffineFixedMatrixSmallNoiseStability.tendsto_affineUnweightedPositiveBranchMass_reciprocalNoise
#print axioms VPSP.R7AffineFixedMatrixSmallNoiseStability.tendsto_reciprocalNoise_zero
