import Research.NoiseSelectedRectification.P1FiniteDimensionalTubeJacobian
import Research.NoiseSelectedRectification.P1TwoNormalGaussianMass

/-!
# A three-variable, codimension-two actual tube bound

This module composes the finite-dimensional COV bridge with the two-normal
Gaussian calculation.  The chart has one tangential and two normal
coordinates, so the resulting mass has the true `epsilon^2/(a₁ a₂)` scale.
It is deliberately an *ambient square chart* theorem.  A future general P1
theorem must still obtain the displayed energy lower bound and its relation to
the rectangular derivative by a normal-bundle/Gram argument.
-/

namespace VPSP.P1ThreeVariableTwoNormalTube

open MeasureTheory Set
open VPSP.P1FiniteDimensionalTubeJacobian
open VPSP.P1TwoNormalGaussianMass
open VPSP.P1GaussianNormalProfile

noncomputable section

variable {G : Type*} [NormedAddCommGroup G]

abbrev ThreeCoordinate : Type := ℝ × (ℝ × ℝ)

local instance : Measure.IsAddHaarMeasure volume (G := ThreeCoordinate) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- The literal one-tangent/two-normal coordinate tube. -/
def twoNormalTubeDomain (tangentSet : Set ℝ) (rho₁ rho₂ : ℝ) : Set ThreeCoordinate :=
  tangentSet ×ˢ (Icc (-rho₁) rho₁ ×ˢ Icc (-rho₂) rho₂)

/-- An actual local COV/tube estimate with two independent normal directions.
The determinant is the full ambient chart determinant; the residual energy is
kept separately, where a later coarea/Gram construction must prove it. -/
theorem integralOn_twoNormalChartImage_le
    (chart : ThreeCoordinate → ThreeCoordinate)
    (derivative : ThreeCoordinate → ThreeCoordinate →L[ℝ] ThreeCoordinate)
    (ambient : ThreeCoordinate → ℝ) (tangential : ℝ → ℝ)
    (residual : ℝ → ℝ × ℝ → G)
    (tangentSet : Set ℝ) (a₁ a₂ epsilon rho₁ rho₂ : ℝ)
    (htangentSet : MeasurableSet tangentSet)
    (hderivative : ∀ z ∈ twoNormalTubeDomain tangentSet rho₁ rho₂,
      HasFDerivWithinAt chart (derivative z)
        (twoNormalTubeDomain tangentSet rho₁ rho₂) z)
    (hinjective : Set.InjOn chart (twoNormalTubeDomain tangentSet rho₁ rho₂))
    (htangential : Integrable tangential volume)
    (htangential_nonneg : ∀ s, 0 ≤ tangential s)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hepsilon : 0 < epsilon)
    (hcoordinate_integrable : IntegrableOn (fun z : ThreeCoordinate =>
      |(derivative z).det| * ambient (chart z))
      (twoNormalTubeDomain tangentSet rho₁ rho₂) volume)
    (hcoordinate_bound : ∀ s ∈ tangentSet, ∀ u ∈ Icc (-rho₁) rho₁,
      ∀ v ∈ Icc (-rho₂) rho₂,
      |(derivative (s, (u, v))).det| * ambient (chart (s, (u, v))) ≤
        tangential s *
          Real.exp (-(‖residual s (u, v)‖ ^ 2) / (2 * epsilon ^ 2)))
    (hnormal_energy : ∀ s ∈ tangentSet, ∀ u ∈ Icc (-rho₁) rho₁,
      ∀ v ∈ Icc (-rho₂) rho₂,
      (a₁ / 2) ^ 2 * u ^ 2 + (a₂ / 2) ^ 2 * v ^ 2 ≤
        ‖residual s (u, v)‖ ^ 2) :
    ∫ x in chart '' twoNormalTubeDomain tangentSet rho₁ rho₂, ambient x ∂volume ≤
      (∫ s : ℝ, tangential s ∂volume) *
        (((2 * Real.sqrt (2 * Real.pi) * epsilon) / a₁) *
          ((2 * Real.sqrt (2 * Real.pi) * epsilon) / a₂)) := by
  let tube : Set ThreeCoordinate := twoNormalTubeDomain tangentSet rho₁ rho₂
  let b₁ : ℝ := (a₁ / 2) ^ 2 / (2 * epsilon ^ 2)
  let b₂ : ℝ := (a₂ / 2) ^ 2 / (2 * epsilon ^ 2)
  have htube : MeasurableSet tube := htangentSet.prod
    (measurableSet_Icc.prod measurableSet_Icc)
  have hb₁ : 0 < b₁ := by dsimp [b₁]; positivity
  have hb₂ : 0 < b₂ := by dsimp [b₂]; positivity
  have hnormal_integrable : Integrable (twoNormalGaussianProfile b₁ b₂) volume :=
    integrable_twoNormalGaussianProfile hb₁ hb₂
  have hmajorant : Integrable (fun z : ThreeCoordinate =>
      tangential z.1 * twoNormalGaussianProfile b₁ b₂ z.2) volume := by
    rw [Measure.volume_eq_prod]
    exact htangential.mul_prod hnormal_integrable
  have hpointwise : ∀ z ∈ tube,
      |(derivative z).det| * ambient (chart z) ≤
        tangential z.1 * twoNormalGaussianProfile b₁ b₂ z.2 := by
    rintro ⟨s, u, v⟩ hz
    have hs : s ∈ tangentSet := hz.1
    have hu : u ∈ Icc (-rho₁) rho₁ := hz.2.1
    have hv : v ∈ Icc (-rho₂) rho₂ := hz.2.2
    have hlikelihood := gaussianLikelihood_le_of_twoNormalEnergyLower
      (residual s) a₁ a₂ epsilon (u, v) hepsilon
      (hnormal_energy s hs u hu v hv)
    have hlikelihood' :
        Real.exp (-(‖residual s (u, v)‖ ^ 2) / (2 * epsilon ^ 2)) ≤
          twoNormalGaussianProfile b₁ b₂ (u, v) := by
      simpa [b₁, b₂] using hlikelihood
    calc
      |(derivative (s, (u, v))).det| * ambient (chart (s, (u, v))) ≤
          tangential s *
            Real.exp (-(‖residual s (u, v)‖ ^ 2) / (2 * epsilon ^ 2)) :=
        hcoordinate_bound s hs u hu v hv
      _ ≤ tangential s * twoNormalGaussianProfile b₁ b₂ (u, v) :=
        mul_le_mul_of_nonneg_left hlikelihood' (htangential_nonneg s)
  calc
    ∫ x in chart '' tube, ambient x ∂volume =
        ∫ z in tube, |(derivative z).det| * ambient (chart z) ∂volume := by
      exact VPSP.P1FiniteDimensionalTubeJacobian.integralOn_image_eq_integralOn_abs_det_fderiv_mul
        chart derivative tube htube (by simpa [tube] using hderivative)
          (by simpa [tube] using hinjective) ambient
    _ ≤ ∫ z in tube, tangential z.1 * twoNormalGaussianProfile b₁ b₂ z.2 ∂volume := by
      exact setIntegral_mono_on hcoordinate_integrable hmajorant.integrableOn htube hpointwise
    _ ≤ ∫ z : ThreeCoordinate, tangential z.1 * twoNormalGaussianProfile b₁ b₂ z.2 ∂volume := by
      apply setIntegral_le_integral hmajorant
      exact ae_of_all volume fun z =>
        mul_nonneg (htangential_nonneg z.1) (by
          unfold twoNormalGaussianProfile
          exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    _ = (∫ s : ℝ, tangential s ∂volume) *
        (∫ n : ℝ × ℝ, twoNormalGaussianProfile b₁ b₂ n ∂volume) := by
      rw [Measure.volume_eq_prod]
      simpa using (integral_prod_mul (μ := volume) (ν := volume)
        tangential (twoNormalGaussianProfile b₁ b₂))
    _ = (∫ s : ℝ, tangential s ∂volume) *
        (Real.sqrt (Real.pi / b₁) * Real.sqrt (Real.pi / b₂)) := by
      rw [integral_twoNormalGaussianProfile b₁ b₂]
    _ = (∫ s : ℝ, tangential s ∂volume) *
        (((2 * Real.sqrt (2 * Real.pi) * epsilon) / a₁) *
          ((2 * Real.sqrt (2 * Real.pi) * epsilon) / a₂)) := by
      rw [show b₁ = (a₁ / 2) ^ 2 / (2 * epsilon ^ 2) by rfl,
        show b₂ = (a₂ / 2) ^ 2 / (2 * epsilon ^ 2) by rfl,
        gaussianMass_halfLinearScale ha₁ hepsilon,
        gaussianMass_halfLinearScale ha₂ hepsilon]

end

end VPSP.P1ThreeVariableTwoNormalTube

#print axioms VPSP.P1ThreeVariableTwoNormalTube.integralOn_twoNormalChartImage_le
