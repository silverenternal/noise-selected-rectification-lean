import Research.NoiseSelectedRectification.R7LogTailScalarEquation49Normalizer
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Euler substitution density atom for the scalar equation-(49) weight

This records the exact pointwise density identity behind the usual Euler
substitution `t = u / (1-u)`.  It deliberately stops before a set-integral
change-of-variables theorem: the repository's Mathlib version has no packaged
Euler--Beta improper-integral theorem for arbitrary real parameters.
-/

namespace VPSP.R7LogTailScalarEulerSubstitutionAtom

open Set
open VPSP.R7LogTailScalarEquation49Normalizer

noncomputable section

/-- The Euler map from `(0,1)` to `(0,∞)`. -/
def scalarEquation49EulerMap (u : ℝ) : ℝ := u / (1 - u)

/-- Its elementary derivative factor. -/
def scalarEquation49EulerJacobian (u : ℝ) : ℝ := (1 - u) ^ (-2 : ℝ)

/-- The Euler-transformed Beta density. -/
def scalarEquation49EulerDensity (beta u : ℝ) : ℝ :=
  u ^ (-((1 : ℝ) / 2)) * (1 - u) ^ (beta - (3 : ℝ) / 2)

/-- Exact pointwise Euler density identity for the literal equation-(49)
weight.  This is the algebraic core required by a future improper
change-of-variables proof of the general Gamma-product normalizer. -/
theorem scalarEquation49_euler_density_identity (beta u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
    scalarEquation49Weight beta (scalarEquation49EulerMap u) *
        scalarEquation49EulerJacobian u =
      scalarEquation49EulerDensity beta u := by
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := by linarith [hu.2]
  have hsum : 1 + scalarEquation49EulerMap u = (1 - u)⁻¹ := by
    unfold scalarEquation49EulerMap
    field_simp
    ring
  have hmap : scalarEquation49EulerMap u = u * (1 - u)⁻¹ := by
    unfold scalarEquation49EulerMap
    rw [div_eq_mul_inv]
  unfold scalarEquation49Weight scalarEquation49EulerJacobian scalarEquation49EulerDensity
  rw [hsum]
  rw [hmap]
  have hinv : 0 ≤ (1 - u)⁻¹ := inv_nonneg.mpr hu1.le
  rw [Real.mul_rpow hu0.le hinv]
  rw [Real.inv_rpow hu1.le]
  rw [Real.inv_rpow hu1.le]
  rw [← Real.rpow_neg hu1.le (-((1 : ℝ) / 2))]
  rw [← Real.rpow_neg hu1.le (-beta)]
  simp only [neg_neg]
  calc
    u ^ (-((1 : ℝ) / 2)) * (1 - u) ^ ((1 : ℝ) / 2) * (1 - u) ^ beta *
        (1 - u) ^ (-2 : ℝ) =
      u ^ (-((1 : ℝ) / 2)) *
        ((1 - u) ^ ((1 : ℝ) / 2) * (1 - u) ^ beta * (1 - u) ^ (-2 : ℝ)) := by ring
    _ = u ^ (-((1 : ℝ) / 2)) *
        ((1 - u) ^ (((1 : ℝ) / 2) + beta) * (1 - u) ^ (-2 : ℝ)) := by
      rw [← Real.rpow_add hu1]
    _ = u ^ (-((1 : ℝ) / 2)) * (1 - u) ^ (beta - (3 : ℝ) / 2) := by
      rw [← Real.rpow_add hu1]
      congr 2
      ring

end

end VPSP.R7LogTailScalarEulerSubstitutionAtom

#print axioms VPSP.R7LogTailScalarEulerSubstitutionAtom.scalarEquation49_euler_density_identity
