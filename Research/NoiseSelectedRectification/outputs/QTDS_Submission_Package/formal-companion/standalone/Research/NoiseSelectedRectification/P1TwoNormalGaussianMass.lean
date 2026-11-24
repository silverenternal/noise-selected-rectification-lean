import Research.NoiseSelectedRectification.P1GaussianNormalProfile

/-!
# Codimension-two Gaussian normal mass from an actual residual

This is the first non-planar-normal analytic step on the P1 path.  It does
not identify a rectangular derivative with a determinant: instead it assumes
the coordinate-invariant content that a future Gram/coarea calculation must
establish, namely an anisotropic lower bound on the *actual squared residual*
in two independent normal coordinates.  Fubini then gives the honest
`epsilon^2 / (a₁ a₂)` normal scale.

The use of two explicit normal coordinates is intentional.  It exposes the
codimension dependence that the older one-normal chart bound cannot express,
without falsely claiming that the present radial `ℝ²` witness already proves
the arbitrary `ℝᵈ → ℝᵐ` theorem.
-/

namespace VPSP.P1TwoNormalGaussianMass

open MeasureTheory Set
open VPSP.P1GaussianNormalProfile

noncomputable section

variable {G : Type*} [NormedAddCommGroup G]

/-- The separable two-normal Gaussian profile in product coordinates. -/
def twoNormalGaussianProfile (b₁ b₂ : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.exp (-(b₁ * z.1 ^ 2)) * Real.exp (-(b₂ * z.2 ^ 2))

theorem integrable_twoNormalGaussianProfile {b₁ b₂ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    Integrable (twoNormalGaussianProfile b₁ b₂) volume := by
  unfold twoNormalGaussianProfile
  rw [Measure.volume_eq_prod]
  simpa using
    (integrable_exp_neg_mul_sq hb₁).mul_prod (integrable_exp_neg_mul_sq hb₂)

theorem integral_twoNormalGaussianProfile (b₁ b₂ : ℝ) :
    ∫ z : ℝ × ℝ, twoNormalGaussianProfile b₁ b₂ z ∂volume =
      Real.sqrt (Real.pi / b₁) * Real.sqrt (Real.pi / b₂) := by
  unfold twoNormalGaussianProfile
  rw [Measure.volume_eq_prod]
  change ∫ z : ℝ × ℝ,
      Real.exp (-(b₁ * z.1 ^ 2)) * Real.exp (-(b₂ * z.2 ^ 2))
      ∂(volume.prod volume) = _
  calc
    ∫ x : ℝ × ℝ, Real.exp (-(b₁ * x.1 ^ 2)) * Real.exp (-(b₂ * x.2 ^ 2))
        ∂(volume.prod volume) =
        (∫ u : ℝ, Real.exp (-(b₁ * u ^ 2)) ∂volume) *
          ∫ v : ℝ, Real.exp (-(b₂ * v ^ 2)) ∂volume := by
      simpa using (integral_prod_mul (μ := volume) (ν := volume)
        (fun u : ℝ => Real.exp (-(b₁ * u ^ 2)))
        (fun v : ℝ => Real.exp (-(b₂ * v ^ 2))))
    _ = Real.sqrt (Real.pi / b₁) * Real.sqrt (Real.pi / b₂) := by
      have hform₁ : (fun u : ℝ => Real.exp (-(b₁ * u ^ 2))) =
          (fun u : ℝ => Real.exp (-b₁ * u ^ 2)) := by
        funext u
        congr 1
        ring
      have hform₂ : (fun v : ℝ => Real.exp (-(b₂ * v ^ 2))) =
          (fun v : ℝ => Real.exp (-b₂ * v ^ 2)) := by
        funext v
        congr 1
        ring
      rw [hform₁, hform₂, integral_gaussian b₁, integral_gaussian b₂]

/-- Pointwise likelihood domination from a two-coordinate anisotropic energy
lower bound.  The left side keeps the literal nonlinear residual norm. -/
theorem gaussianLikelihood_le_of_twoNormalEnergyLower
    (residual : ℝ × ℝ → G) (a₁ a₂ epsilon : ℝ) (z : ℝ × ℝ)
    (hepsilon : 0 < epsilon)
    (henergy : (a₁ / 2) ^ 2 * z.1 ^ 2 + (a₂ / 2) ^ 2 * z.2 ^ 2 ≤
      ‖residual z‖ ^ 2) :
    Real.exp (-(‖residual z‖ ^ 2) / (2 * epsilon ^ 2)) ≤
      twoNormalGaussianProfile
        ((a₁ / 2) ^ 2 / (2 * epsilon ^ 2))
        ((a₂ / 2) ^ 2 / (2 * epsilon ^ 2)) z := by
  unfold twoNormalGaussianProfile
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hden : 0 < 2 * epsilon ^ 2 := by positivity
  have hdiv :
      ((a₁ / 2) ^ 2 * z.1 ^ 2 + (a₂ / 2) ^ 2 * z.2 ^ 2) /
          (2 * epsilon ^ 2) ≤
        ‖residual z‖ ^ 2 / (2 * epsilon ^ 2) :=
    div_le_div_of_nonneg_right henergy hden.le
  calc
    -(‖residual z‖ ^ 2) / (2 * epsilon ^ 2) =
        -(‖residual z‖ ^ 2 / (2 * epsilon ^ 2)) := by ring
    _ ≤ -((a₁ / 2) ^ 2 * z.1 ^ 2 + (a₂ / 2) ^ 2 * z.2 ^ 2) /
          (2 * epsilon ^ 2) := by
      rw [neg_div]
      exact neg_le_neg hdiv
    _ = -(((a₁ / 2) ^ 2 / (2 * epsilon ^ 2)) * z.1 ^ 2) +
          -(((a₂ / 2) ^ 2 / (2 * epsilon ^ 2)) * z.2 ^ 2) := by ring

/-- A literal nonlinear residual with two independent normal energy scales
has the expected codimension-two Gaussian mass bound on every rectangular
normal window.  The `epsilon²/(a₁ a₂)` factor is derived, not supplied as a
chart majorant. -/
theorem gaussianRectangleMass_of_twoNormalEnergyLower
    (residual : ℝ × ℝ → G) (a₁ a₂ epsilon rho₁ rho₂ : ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hepsilon : 0 < epsilon)
    (hintegrable : IntegrableOn (fun z : ℝ × ℝ =>
      Real.exp (-(‖residual z‖ ^ 2) / (2 * epsilon ^ 2)))
      (Icc (-rho₁) rho₁ ×ˢ Icc (-rho₂) rho₂) volume)
    (henergy : ∀ z ∈ (Icc (-rho₁) rho₁ ×ˢ Icc (-rho₂) rho₂),
      (a₁ / 2) ^ 2 * z.1 ^ 2 + (a₂ / 2) ^ 2 * z.2 ^ 2 ≤
        ‖residual z‖ ^ 2) :
    ∫ z in (Icc (-rho₁) rho₁ ×ˢ Icc (-rho₂) rho₂),
      Real.exp (-(‖residual z‖ ^ 2) / (2 * epsilon ^ 2)) ∂volume ≤
        ((2 * Real.sqrt (2 * Real.pi) * epsilon) / a₁) *
          ((2 * Real.sqrt (2 * Real.pi) * epsilon) / a₂) := by
  let b₁ : ℝ := (a₁ / 2) ^ 2 / (2 * epsilon ^ 2)
  let b₂ : ℝ := (a₂ / 2) ^ 2 / (2 * epsilon ^ 2)
  let window : Set (ℝ × ℝ) := Icc (-rho₁) rho₁ ×ˢ Icc (-rho₂) rho₂
  have hb₁ : 0 < b₁ := by dsimp [b₁]; positivity
  have hb₂ : 0 < b₂ := by dsimp [b₂]; positivity
  have hwindow : MeasurableSet window := measurableSet_Icc.prod measurableSet_Icc
  have hmajorant : Integrable (twoNormalGaussianProfile b₁ b₂) volume :=
    integrable_twoNormalGaussianProfile hb₁ hb₂
  calc
    ∫ z in (Icc (-rho₁) rho₁ ×ˢ Icc (-rho₂) rho₂),
        Real.exp (-(‖residual z‖ ^ 2) / (2 * epsilon ^ 2)) ∂volume ≤
        ∫ z in window, twoNormalGaussianProfile b₁ b₂ z ∂volume := by
      apply setIntegral_mono_on hintegrable hmajorant.integrableOn hwindow
      intro z hz
      exact gaussianLikelihood_le_of_twoNormalEnergyLower residual a₁ a₂ epsilon z
        hepsilon (by simpa [window] using henergy z hz)
    _ ≤ ∫ z : ℝ × ℝ, twoNormalGaussianProfile b₁ b₂ z ∂volume := by
      apply setIntegral_le_integral hmajorant
      exact ae_of_all volume fun z =>
        mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    _ = Real.sqrt (Real.pi / b₁) * Real.sqrt (Real.pi / b₂) :=
      integral_twoNormalGaussianProfile b₁ b₂
    _ = ((2 * Real.sqrt (2 * Real.pi) * epsilon) / a₁) *
          ((2 * Real.sqrt (2 * Real.pi) * epsilon) / a₂) := by
      rw [show b₁ = (a₁ / 2) ^ 2 / (2 * epsilon ^ 2) by rfl,
        show b₂ = (a₂ / 2) ^ 2 / (2 * epsilon ^ 2) by rfl,
        gaussianMass_halfLinearScale ha₁ hepsilon,
        gaussianMass_halfLinearScale ha₂ hepsilon]

end

end VPSP.P1TwoNormalGaussianMass

#print axioms VPSP.P1TwoNormalGaussianMass.integral_twoNormalGaussianProfile
#print axioms VPSP.P1TwoNormalGaussianMass.gaussianLikelihood_le_of_twoNormalEnergyLower
#print axioms VPSP.P1TwoNormalGaussianMass.gaussianRectangleMass_of_twoNormalEnergyLower
