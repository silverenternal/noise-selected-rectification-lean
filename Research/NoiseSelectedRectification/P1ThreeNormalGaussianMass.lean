import Research.NoiseSelectedRectification.P1TwoNormalGaussianMass

/-!
# Codimension-three Gaussian normal mass from an actual residual

This is the next genuine higher-codimension local step in the P1 programme.
It retains three separately certified lower normal scales and proves the
normal `epsilon^3 / (a₁ a₂ a₃)` factor by Fubini.  In particular, it never
replaces the three scales by a product Jacobian: the latter cannot certify a
normal window or an anisotropic residual lower bound on its own.

The result is still a local coordinate theorem.  A future arbitrary-rank
normal-bundle/coarea bridge must produce the displayed energy inequality from
a nonlinear map and identify its coordinate scales with the appropriate
rectangular Gram geometry.
-/

namespace VPSP.P1ThreeNormalGaussianMass

open MeasureTheory Set
open VPSP.P1GaussianNormalProfile
open VPSP.P1TwoNormalGaussianMass

noncomputable section

variable {G : Type*} [NormedAddCommGroup G]

/-- Three independent normal coordinates, grouped so product-measure Fubini
is explicit. -/
abbrev ThreeNormalCoordinate : Type := ℝ × (ℝ × ℝ)

/-- The separable three-normal Gaussian profile in product coordinates. -/
def threeNormalGaussianProfile (b₁ b₂ b₃ : ℝ) (z : ThreeNormalCoordinate) : ℝ :=
  Real.exp (-(b₁ * z.1 ^ 2)) * twoNormalGaussianProfile b₂ b₃ z.2

theorem integrable_threeNormalGaussianProfile {b₁ b₂ b₃ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) :
    Integrable (threeNormalGaussianProfile b₁ b₂ b₃) volume := by
  unfold threeNormalGaussianProfile
  rw [Measure.volume_eq_prod]
  simpa using (integrable_exp_neg_mul_sq hb₁).mul_prod
    (integrable_twoNormalGaussianProfile hb₂ hb₃)

theorem integral_threeNormalGaussianProfile (b₁ b₂ b₃ : ℝ) :
    ∫ z : ThreeNormalCoordinate, threeNormalGaussianProfile b₁ b₂ b₃ z ∂volume =
      Real.sqrt (Real.pi / b₁) *
        (Real.sqrt (Real.pi / b₂) * Real.sqrt (Real.pi / b₃)) := by
  unfold threeNormalGaussianProfile
  rw [Measure.volume_eq_prod]
  change ∫ z : ℝ × (ℝ × ℝ),
      Real.exp (-(b₁ * z.1 ^ 2)) *
        (Real.exp (-(b₂ * z.2.1 ^ 2)) * Real.exp (-(b₃ * z.2.2 ^ 2)))
      ∂(volume.prod volume) = _
  calc
    ∫ z : ℝ × (ℝ × ℝ),
        Real.exp (-(b₁ * z.1 ^ 2)) *
          (Real.exp (-(b₂ * z.2.1 ^ 2)) * Real.exp (-(b₃ * z.2.2 ^ 2)))
        ∂(volume.prod volume) =
        (∫ u : ℝ, Real.exp (-(b₁ * u ^ 2)) ∂volume) *
          ∫ v : ℝ × ℝ,
            Real.exp (-(b₂ * v.1 ^ 2)) * Real.exp (-(b₃ * v.2 ^ 2)) ∂volume := by
      simpa using (integral_prod_mul (μ := volume) (ν := volume)
        (fun u : ℝ => Real.exp (-(b₁ * u ^ 2)))
        (fun v : ℝ × ℝ => Real.exp (-(b₂ * v.1 ^ 2)) * Real.exp (-(b₃ * v.2 ^ 2))))
    _ = Real.sqrt (Real.pi / b₁) *
        (Real.sqrt (Real.pi / b₂) * Real.sqrt (Real.pi / b₃)) := by
      have hform : (fun u : ℝ => Real.exp (-(b₁ * u ^ 2))) =
          (fun u : ℝ => Real.exp (-b₁ * u ^ 2)) := by
        funext u
        congr 1
        ring
      rw [hform, integral_gaussian b₁]
      congr 1
      simpa only [twoNormalGaussianProfile] using
        integral_twoNormalGaussianProfile b₂ b₃

/-- Pointwise domination of the actual nonlinear likelihood from a genuine
three-direction residual-energy lower bound. -/
theorem gaussianLikelihood_le_of_threeNormalEnergyLower
    (residual : ThreeNormalCoordinate → G) (a₁ a₂ a₃ epsilon : ℝ)
    (z : ThreeNormalCoordinate) (hepsilon : 0 < epsilon)
    (henergy : (a₁ / 2) ^ 2 * z.1 ^ 2 + (a₂ / 2) ^ 2 * z.2.1 ^ 2 +
        (a₃ / 2) ^ 2 * z.2.2 ^ 2 ≤ ‖residual z‖ ^ 2) :
    Real.exp (-(‖residual z‖ ^ 2) / (2 * epsilon ^ 2)) ≤
      threeNormalGaussianProfile
        ((a₁ / 2) ^ 2 / (2 * epsilon ^ 2))
        ((a₂ / 2) ^ 2 / (2 * epsilon ^ 2))
        ((a₃ / 2) ^ 2 / (2 * epsilon ^ 2)) z := by
  unfold threeNormalGaussianProfile twoNormalGaussianProfile
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hden : 0 < 2 * epsilon ^ 2 := by positivity
  have hdiv :
      ((a₁ / 2) ^ 2 * z.1 ^ 2 + (a₂ / 2) ^ 2 * z.2.1 ^ 2 +
          (a₃ / 2) ^ 2 * z.2.2 ^ 2) / (2 * epsilon ^ 2) ≤
        ‖residual z‖ ^ 2 / (2 * epsilon ^ 2) :=
    div_le_div_of_nonneg_right henergy hden.le
  calc
    -(‖residual z‖ ^ 2) / (2 * epsilon ^ 2) =
        -(‖residual z‖ ^ 2 / (2 * epsilon ^ 2)) := by ring
    _ ≤ -((a₁ / 2) ^ 2 * z.1 ^ 2 + (a₂ / 2) ^ 2 * z.2.1 ^ 2 +
          (a₃ / 2) ^ 2 * z.2.2 ^ 2) / (2 * epsilon ^ 2) := by
      rw [neg_div]
      exact neg_le_neg hdiv
    _ = -(((a₁ / 2) ^ 2 / (2 * epsilon ^ 2)) * z.1 ^ 2) +
          (-(((a₂ / 2) ^ 2 / (2 * epsilon ^ 2)) * z.2.1 ^ 2) +
            -(((a₃ / 2) ^ 2 / (2 * epsilon ^ 2)) * z.2.2 ^ 2)) := by ring

/-- A literal nonlinear residual with three independent normal energy scales
has the expected codimension-three Gaussian normal mass.  The scale is
derived by Fubini from the actual residual inequality; it is not a supplied
chart envelope. -/
theorem gaussianBoxMass_of_threeNormalEnergyLower
    (residual : ThreeNormalCoordinate → G) (a₁ a₂ a₃ epsilon rho₁ rho₂ rho₃ : ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hepsilon : 0 < epsilon)
    (hintegrable : IntegrableOn (fun z : ThreeNormalCoordinate =>
      Real.exp (-(‖residual z‖ ^ 2) / (2 * epsilon ^ 2)))
      (Icc (-rho₁) rho₁ ×ˢ (Icc (-rho₂) rho₂ ×ˢ Icc (-rho₃) rho₃)) volume)
    (henergy : ∀ z ∈ (Icc (-rho₁) rho₁ ×ˢ (Icc (-rho₂) rho₂ ×ˢ Icc (-rho₃) rho₃)),
      (a₁ / 2) ^ 2 * z.1 ^ 2 + (a₂ / 2) ^ 2 * z.2.1 ^ 2 +
        (a₃ / 2) ^ 2 * z.2.2 ^ 2 ≤ ‖residual z‖ ^ 2) :
    ∫ z in (Icc (-rho₁) rho₁ ×ˢ (Icc (-rho₂) rho₂ ×ˢ Icc (-rho₃) rho₃)),
      Real.exp (-(‖residual z‖ ^ 2) / (2 * epsilon ^ 2)) ∂volume ≤
        ((2 * Real.sqrt (2 * Real.pi) * epsilon) / a₁) *
          (((2 * Real.sqrt (2 * Real.pi) * epsilon) / a₂) *
            ((2 * Real.sqrt (2 * Real.pi) * epsilon) / a₃)) := by
  let b₁ : ℝ := (a₁ / 2) ^ 2 / (2 * epsilon ^ 2)
  let b₂ : ℝ := (a₂ / 2) ^ 2 / (2 * epsilon ^ 2)
  let b₃ : ℝ := (a₃ / 2) ^ 2 / (2 * epsilon ^ 2)
  let window : Set ThreeNormalCoordinate :=
    Icc (-rho₁) rho₁ ×ˢ (Icc (-rho₂) rho₂ ×ˢ Icc (-rho₃) rho₃)
  have hb₁ : 0 < b₁ := by dsimp [b₁]; positivity
  have hb₂ : 0 < b₂ := by dsimp [b₂]; positivity
  have hb₃ : 0 < b₃ := by dsimp [b₃]; positivity
  have hwindow : MeasurableSet window :=
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hmajorant : Integrable (threeNormalGaussianProfile b₁ b₂ b₃) volume :=
    integrable_threeNormalGaussianProfile hb₁ hb₂ hb₃
  calc
    ∫ z in (Icc (-rho₁) rho₁ ×ˢ (Icc (-rho₂) rho₂ ×ˢ Icc (-rho₃) rho₃)),
        Real.exp (-(‖residual z‖ ^ 2) / (2 * epsilon ^ 2)) ∂volume ≤
        ∫ z in window, threeNormalGaussianProfile b₁ b₂ b₃ z ∂volume := by
      apply setIntegral_mono_on hintegrable hmajorant.integrableOn hwindow
      intro z hz
      exact gaussianLikelihood_le_of_threeNormalEnergyLower residual a₁ a₂ a₃ epsilon z
        hepsilon (by simpa [window] using henergy z hz)
    _ ≤ ∫ z : ThreeNormalCoordinate, threeNormalGaussianProfile b₁ b₂ b₃ z ∂volume := by
      apply setIntegral_le_integral hmajorant
      exact ae_of_all volume fun z =>
        mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    _ = Real.sqrt (Real.pi / b₁) *
        (Real.sqrt (Real.pi / b₂) * Real.sqrt (Real.pi / b₃)) :=
      integral_threeNormalGaussianProfile b₁ b₂ b₃
    _ = ((2 * Real.sqrt (2 * Real.pi) * epsilon) / a₁) *
          (((2 * Real.sqrt (2 * Real.pi) * epsilon) / a₂) *
            ((2 * Real.sqrt (2 * Real.pi) * epsilon) / a₃)) := by
      rw [show b₁ = (a₁ / 2) ^ 2 / (2 * epsilon ^ 2) by rfl,
        show b₂ = (a₂ / 2) ^ 2 / (2 * epsilon ^ 2) by rfl,
        show b₃ = (a₃ / 2) ^ 2 / (2 * epsilon ^ 2) by rfl,
        gaussianMass_halfLinearScale ha₁ hepsilon,
        gaussianMass_halfLinearScale ha₂ hepsilon,
        gaussianMass_halfLinearScale ha₃ hepsilon]

end

end VPSP.P1ThreeNormalGaussianMass

#print axioms VPSP.P1ThreeNormalGaussianMass.integral_threeNormalGaussianProfile
#print axioms VPSP.P1ThreeNormalGaussianMass.gaussianLikelihood_le_of_threeNormalEnergyLower
#print axioms VPSP.P1ThreeNormalGaussianMass.gaussianBoxMass_of_threeNormalEnergyLower
