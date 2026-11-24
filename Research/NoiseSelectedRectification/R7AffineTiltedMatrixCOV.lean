import Research.NoiseSelectedRectification.R7AffineTiltedTranslationCOV

namespace VPSP.R7AffineTiltedMatrixCOV

open Matrix MeasureTheory
noncomputable section

/-- Exact q-dimensional linear Jacobian identity on literal finite coordinate
space. It applies to arbitrary continuous tilts after composing the tilt with
an invertible matrix coordinate map. -/
theorem integral_comp_matrix_mulVec_eq {q : ℕ}
    (f : (Fin q → ℝ) → ℝ) (hf : Continuous f)
    (A : Matrix (Fin q) (Fin q) ℝ) (hdet : A.det ≠ 0) :
    (∫ x : Fin q → ℝ, f (A.mulVec x)) =
      |A.det|⁻¹ * ∫ u : Fin q → ℝ, f u := by
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet
  calc
    (∫ x : Fin q → ℝ, f (A.mulVec x)) =
        ∫ u : Fin q → ℝ, f u ∂Measure.map (Matrix.toLin' A) volume := by
      symm
      apply MeasureTheory.integral_map
      · exact (LinearMap.continuous_on_pi (Matrix.toLin' A)).measurable.aemeasurable
      · exact hf.aestronglyMeasurable
    _ = ∫ u : Fin q → ℝ, f u ∂(ENNReal.ofReal |A.det⁻¹| • volume) := by rw [hmap]
    _ = |A.det|⁻¹ * ∫ u : Fin q → ℝ, f u := by
      rw [MeasureTheory.integral_smul_measure]
      congr 1
      rw [ENNReal.toReal_ofReal]
      · rw [abs_inv]
      · exact abs_nonneg _

end
end VPSP.R7AffineTiltedMatrixCOV

namespace VPSP.R7AffineTiltedMatrixCOV

open Matrix MeasureTheory
open VPSP.R7MatrixGaussianKernelReduction
noncomputable section

/-- Exact q-dimensional affine-normal coordinate change for an arbitrary
continuous tilt.  The left integrand is written in pullback form: `w (A x)`
so `u = A x` turns its Gaussian energy into the standard coordinate energy
and contributes precisely `|det A|⁻¹`. -/
theorem integral_matrixGaussian_pullbackTilt_eq {q : ℕ}
    (w : (Fin q → ℝ) → ℝ) (hw : Continuous w)
    (A : Matrix (Fin q) (Fin q) ℝ) (s : ℝ) (hdet : A.det ≠ 0) :
    (∫ x : Fin q → ℝ,
      w (A.mulVec x) * Real.exp (-(s * normalEnergy (A.mulVec x)) / 2)) =
      |A.det|⁻¹ * ∫ u : Fin q → ℝ,
        w u * Real.exp (-(s * normalEnergy u) / 2) := by
  let f : (Fin q → ℝ) → ℝ := fun u =>
    w u * Real.exp (-(s * normalEnergy u) / 2)
  have hf : Continuous f := by
    dsimp [f, normalEnergy]
    fun_prop
  simpa [f] using integral_comp_matrix_mulVec_eq f hf A hdet


end
end VPSP.R7AffineTiltedMatrixCOV

#print axioms VPSP.R7AffineTiltedMatrixCOV.integral_comp_matrix_mulVec_eq
#print axioms VPSP.R7AffineTiltedMatrixCOV.integral_matrixGaussian_pullbackTilt_eq

namespace VPSP.R7AffineTiltedMatrixCOV

open Matrix MeasureTheory
open VPSP.R7SquareMatrixGaussianIntegral
noncomputable section

/-- The literal Euclidean-space form of the finite-dimensional determinant
change-of-variables formula.  It is valid for every continuous integrand,
including arbitrary bounded continuous prior or phase tilts. -/
theorem integral_comp_euclideanMatrixMap_eq {q : ℕ}
    (f : EuclideanSpace ℝ (Fin q) → ℝ) (hf : Continuous f)
    (A : Matrix (Fin q) (Fin q) ℝ) (hdet : A.det ≠ 0) :
    (∫ x : EuclideanSpace ℝ (Fin q), f (euclideanMatrixMap A x)) =
      |A.det|⁻¹ * ∫ u : EuclideanSpace ℝ (Fin q), f u := by
  let g : (Fin q → ℝ) → ℝ := fun u => f (WithLp.toLp 2 u)
  have hg : Continuous g := hf.comp (PiLp.continuous_toLp 2 fun _ : Fin q => ℝ)
  have hpi := integral_comp_matrix_mulVec_eq g hg A hdet
  have hto := (PiLp.volume_preserving_toLp (Fin q)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin q → ℝ)).measurableEmbedding f
  have hof := (PiLp.volume_preserving_ofLp (Fin q)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin q → ℝ)).symm.measurableEmbedding
      (fun u : Fin q → ℝ => f (WithLp.toLp 2 (A.mulVec u)))
  calc
    (∫ x : EuclideanSpace ℝ (Fin q), f (euclideanMatrixMap A x)) =
        ∫ u : Fin q → ℝ, f (WithLp.toLp 2 (A.mulVec u)) := by
      rw [← hof]
      congr 1
    _ = |A.det|⁻¹ * ∫ u : Fin q → ℝ, f (WithLp.toLp 2 u) := hpi
    _ = |A.det|⁻¹ * ∫ u : EuclideanSpace ℝ (Fin q), f u := by rw [hto]

end
end VPSP.R7AffineTiltedMatrixCOV

#print axioms VPSP.R7AffineTiltedMatrixCOV.integral_comp_euclideanMatrixMap_eq

namespace VPSP.R7AffineTiltedMatrixCOV

open Matrix MeasureTheory
open VPSP.R7SquareMatrixGaussianIntegral
noncomputable section

/-- Exact Euclidean q-dimensional Gaussian coordinate change for any
continuous tilt. This is the matrix analogue of the one-dimensional affine
formula: `u = A x` and the full Jacobian is `|det A|⁻¹`. -/
theorem integral_euclideanMatrixGaussian_pullbackTilt_eq {q : ℕ}
    (w : EuclideanSpace ℝ (Fin q) → ℝ) (hw : Continuous w)
    (A : Matrix (Fin q) (Fin q) ℝ) (s : ℝ) (hdet : A.det ≠ 0) :
    (∫ x : EuclideanSpace ℝ (Fin q),
      w (euclideanMatrixMap A x) * Real.exp (-(s * ‖euclideanMatrixMap A x‖ ^ 2) / 2)) =
      |A.det|⁻¹ * ∫ u : EuclideanSpace ℝ (Fin q),
        w u * Real.exp (-(s * ‖u‖ ^ 2) / 2) := by
  let f : EuclideanSpace ℝ (Fin q) → ℝ := fun u =>
    w u * Real.exp (-(s * ‖u‖ ^ 2) / 2)
  have hf : Continuous f := by
    dsimp [f]
    fun_prop
  simpa [f] using integral_comp_euclideanMatrixMap_eq f hf A hdet

end
end VPSP.R7AffineTiltedMatrixCOV

#print axioms VPSP.R7AffineTiltedMatrixCOV.integral_euclideanMatrixGaussian_pullbackTilt_eq

namespace VPSP.R7AffineTiltedMatrixCOV

open Matrix MeasureTheory
open VPSP.R7SquareMatrixGaussianIntegral
noncomputable section

/-- Adding an affine centre to the q-dimensional matrix formula.  A continuous
bounded tilt may be chosen freely; its pullback is evaluated at `A (x-c)`.
This is an exact finite-dimensional coordinate identity, with no small-noise
or nonlinear-phase assertion. -/
theorem integral_affineEuclideanMatrixGaussian_pullbackTilt_eq {q : ℕ}
    (w : EuclideanSpace ℝ (Fin q) → ℝ) (hw : Continuous w)
    (A : Matrix (Fin q) (Fin q) ℝ) (s : ℝ) (c : EuclideanSpace ℝ (Fin q))
    (hdet : A.det ≠ 0) :
    (∫ x : EuclideanSpace ℝ (Fin q),
      w (euclideanMatrixMap A (x - c)) *
        Real.exp (-(s * ‖euclideanMatrixMap A (x - c)‖ ^ 2) / 2)) =
      |A.det|⁻¹ * ∫ u : EuclideanSpace ℝ (Fin q),
        w u * Real.exp (-(s * ‖u‖ ^ 2) / 2) := by
  let g : EuclideanSpace ℝ (Fin q) → ℝ := fun z =>
    w (euclideanMatrixMap A z) * Real.exp (-(s * ‖euclideanMatrixMap A z‖ ^ 2) / 2)
  have htranslate :=
    (measurePreserving_add_left volume (-c)).integral_comp
      (Homeomorph.addLeft (-c)).measurableEmbedding g
  calc
    (∫ x : EuclideanSpace ℝ (Fin q),
      w (euclideanMatrixMap A (x - c)) *
        Real.exp (-(s * ‖euclideanMatrixMap A (x - c)‖ ^ 2) / 2)) =
        ∫ z : EuclideanSpace ℝ (Fin q), g z := by
      simpa [g, Function.comp_def, sub_eq_add_neg, add_comm] using htranslate
    _ = |A.det|⁻¹ * ∫ u : EuclideanSpace ℝ (Fin q),
        w u * Real.exp (-(s * ‖u‖ ^ 2) / 2) :=
      integral_euclideanMatrixGaussian_pullbackTilt_eq w hw A s hdet

end
end VPSP.R7AffineTiltedMatrixCOV

#print axioms VPSP.R7AffineTiltedMatrixCOV.integral_affineEuclideanMatrixGaussian_pullbackTilt_eq
