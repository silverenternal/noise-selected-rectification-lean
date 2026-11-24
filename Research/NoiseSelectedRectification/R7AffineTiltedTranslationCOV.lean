import Research.NoiseSelectedRectification.R7AffineFixedMatrixBoundedTiltCutoffTail

/-!
# Exact centre-translation identity for tilted affine Gaussian fibres

For every real-valued tilt, translating an affine normal fibre to its centre
is an exact Lebesgue integral identity.  This is a genuine finite-dimensional
coordinate-change atom.  It isolates the centre from the tilt without making
any unjustified claim about a further matrix change of variables.
-/

namespace VPSP.R7AffineTiltedTranslationCOV

open Matrix MeasureTheory
open VPSP.P2LinearNormalGaussianMass
open VPSP.R7MatrixGaussianKernelReduction
open VPSP.R7AffineBranchFixedMatrixPhaseBridge
open VPSP.R7AffineFixedMatrixBoundedTiltCutoffTail

noncomputable section

/-- Translating the centre of an affine precision Gaussian also translates an
arbitrary tilt exactly.  No integrability hypothesis is needed because the
Bochner integral is defined for every integrand. -/
theorem integral_affinePrecisionTiltedKernel_eq_centered
    {q : ℕ} (w : EuclideanSpace ℝ (Fin q) → ℝ)
    (A : Matrix (Fin q) (Fin q) ℝ) (s : ℝ)
    (c : EuclideanSpace ℝ (Fin q)) :
    (∫ x : EuclideanSpace ℝ (Fin q), affinePrecisionTiltedKernel w A s c x) =
      ∫ u : EuclideanSpace ℝ (Fin q),
        w (c + u) * Real.exp (-(s * gramEnergy A (WithLp.ofLp u)) / 2) := by
  let g : EuclideanSpace ℝ (Fin q) → ℝ := fun u =>
    w (c + u) * Real.exp (-(s * gramEnergy A (WithLp.ofLp u)) / 2)
  have htranslate :=
    (measurePreserving_add_left volume (-c)).integral_comp
      (Homeomorph.addLeft (-c)).measurableEmbedding g
  simpa [g, affinePrecisionTiltedKernel, affinePrecisionKernel,
    Function.comp_def, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using htranslate

/-- The same identity in product form, directly suitable for a bounded
continuous prior or phase tilt. -/
theorem integral_tilt_mul_affinePrecisionKernel_eq_centered
    {q : ℕ} (w : EuclideanSpace ℝ (Fin q) → ℝ)
    (A : Matrix (Fin q) (Fin q) ℝ) (s : ℝ)
    (c : EuclideanSpace ℝ (Fin q)) :
    (∫ x : EuclideanSpace ℝ (Fin q), w x * affinePrecisionKernel A s c x) =
      ∫ u : EuclideanSpace ℝ (Fin q),
        w (c + u) * Real.exp (-(s * gramEnergy A (WithLp.ofLp u)) / 2) := by
  exact integral_affinePrecisionTiltedKernel_eq_centered w A s c

end

end VPSP.R7AffineTiltedTranslationCOV

#print axioms VPSP.R7AffineTiltedTranslationCOV.integral_affinePrecisionTiltedKernel_eq_centered
#print axioms VPSP.R7AffineTiltedTranslationCOV.integral_tilt_mul_affinePrecisionKernel_eq_centered

namespace VPSP.R7AffineTiltedTranslationCOV

open MeasureTheory

/-- In one finite dimension, a nonzero affine normal coordinate has the full
Jacobian formula for an arbitrary real tilt.  This is the exact `u = a(x-c)`
change-of-variables identity; it is intentionally stated separately from the
higher-dimensional fixed-matrix bridge. -/
theorem integral_oneDim_affinePrecisionTilt_eq_pullback
    (w : ℝ → ℝ) (a s c : ℝ) (ha : a ≠ 0) :
    (∫ x : ℝ, w x * Real.exp (-(s * (a * (x - c)) ^ 2) / 2)) =
      |a|⁻¹ * ∫ u : ℝ,
        w (c + u / a) * Real.exp (-(s * u ^ 2) / 2) := by
  let f : ℝ → ℝ := fun x =>
    w x * Real.exp (-(s * (a * (x - c)) ^ 2) / 2)
  let g : ℝ → ℝ := fun u =>
    w (c + u / a) * Real.exp (-(s * u ^ 2) / 2)
  have htranslate :=
    (measurePreserving_add_left volume c).integral_comp
      (Homeomorph.addLeft c).measurableEmbedding f
  calc
    (∫ x : ℝ, w x * Real.exp (-(s * (a * (x - c)) ^ 2) / 2)) =
        ∫ x : ℝ, f (c + x) := by
          simpa [f, Function.comp_def, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
            using htranslate.symm
    _ = ∫ x : ℝ, g (a * x) := by
          congr 1
          funext x
          simp only [f, g]
          field_simp
          ring_nf
    _ = |a⁻¹| * ∫ u : ℝ, g u := by
          simpa using (Measure.integral_comp_mul_left g a)
    _ = |a|⁻¹ * ∫ u : ℝ,
        w (c + u / a) * Real.exp (-(s * u ^ 2) / 2) := by
          rw [abs_inv]

end VPSP.R7AffineTiltedTranslationCOV

#print axioms VPSP.R7AffineTiltedTranslationCOV.integral_oneDim_affinePrecisionTilt_eq_pullback
