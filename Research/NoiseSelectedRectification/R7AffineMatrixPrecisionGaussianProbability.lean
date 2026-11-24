import Research.NoiseSelectedRectification.R7SquareMatrixPrecisionGaussianProbability

/-!
# Affine square-matrix precision Gaussian probability kernel

A positive-precision nondegenerate square R7 Gaussian remains an exactly
normalized probability density after translation to an arbitrary Euclidean
centre.  This packages the fixed-matrix exact normalization into the affine
coordinate form used by local phase charts.
-/

namespace VPSP.R7AffineMatrixPrecisionGaussianProbability

open Matrix MeasureTheory
open VPSP.P2LinearNormalGaussianMass
open VPSP.R7MatrixGaussianKernelReduction
open VPSP.R7SquareMatrixGaussianIntegral
open VPSP.R7SquareMatrixPrecisionGaussianIntegral
open VPSP.R7SquareMatrixPrecisionGaussianProbability

noncomputable section

/-- The explicitly normalized positive-precision square-matrix Gaussian
centred at `c`, expressed in Euclidean coordinates. -/
def affineSquareMatrixPrecisionGaussianDensity {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) (s : ℝ)
    (c x : EuclideanSpace ℝ (Fin q)) : ℝ :=
  squareMatrixPrecisionGaussianDensity A s (x - c)

/-- Translation to an arbitrary Euclidean centre preserves integrability of
an exactly normalized positive-precision square-matrix R7 Gaussian. -/
theorem integrable_affineSquareMatrixPrecisionGaussianDensity {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ} (hs : 0 < s) (hdet : A.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) :
    Integrable (affineSquareMatrixPrecisionGaussianDensity A s c) := by
  let g : EuclideanSpace ℝ (Fin q) → ℝ :=
    squareMatrixPrecisionGaussianDensity A s
  have hpres := measurePreserving_add_left volume (-c)
  have hg : AEStronglyMeasurable g volume :=
    (integrable_squareMatrixPrecisionGaussianDensity A hs hdet).aestronglyMeasurable
  have hcomp : Integrable (g ∘ fun x : EuclideanSpace ℝ (Fin q) => -c + x) :=
    (hpres.integrable_comp hg).mpr
      (integrable_squareMatrixPrecisionGaussianDensity A hs hdet)
  change Integrable (fun x : EuclideanSpace ℝ (Fin q) => g (x - c))
  simpa [Function.comp_def, sub_eq_add_neg, add_comm] using hcomp

/-- Every affine positive-precision nondegenerate square-matrix R7 Gaussian
has exact Euclidean mass one. -/
theorem integral_affineSquareMatrixPrecisionGaussianDensity_eq_one {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ} (hs : 0 < s) (hdet : A.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) :
    (∫ x : EuclideanSpace ℝ (Fin q),
      affineSquareMatrixPrecisionGaussianDensity A s c x) = 1 := by
  let g : EuclideanSpace ℝ (Fin q) → ℝ :=
    squareMatrixPrecisionGaussianDensity A s
  have htranslate :=
    (measurePreserving_add_left volume (-c)).integral_comp
      (Homeomorph.addLeft (-c)).measurableEmbedding g
  have htranslate' :
      (∫ x : EuclideanSpace ℝ (Fin q),
        affineSquareMatrixPrecisionGaussianDensity A s c x) =
        ∫ y : EuclideanSpace ℝ (Fin q), g y := by
    simpa [affineSquareMatrixPrecisionGaussianDensity, g, Function.comp_def,
      sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using htranslate
  rw [htranslate', integral_squareMatrixPrecisionGaussianDensity_eq_one A hs hdet]

end

end VPSP.R7AffineMatrixPrecisionGaussianProbability

#print axioms VPSP.R7AffineMatrixPrecisionGaussianProbability.integrable_affineSquareMatrixPrecisionGaussianDensity
#print axioms VPSP.R7AffineMatrixPrecisionGaussianProbability.integral_affineSquareMatrixPrecisionGaussianDensity_eq_one
