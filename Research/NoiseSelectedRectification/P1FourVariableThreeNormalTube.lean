import Research.NoiseSelectedRectification.P1FiniteDimensionalTubeJacobian
import Research.NoiseSelectedRectification.P1ThreeNormalGaussianMass

/-!
# A four-variable, codimension-three actual tube bound

This composes an honest square-chart change of variables with the
three-normal nonlinear residual calculation.  It gives the local
`epsilon^3/(a₁ a₂ a₃)` scaling in one tangential and three normal coordinates,
while retaining the full chart determinant.  It is deliberately not labelled
a coarea theorem: it assumes the actual chart and energy inequality which a
general nonlinear normal-bundle argument must still construct.
-/

namespace VPSP.P1FourVariableThreeNormalTube

open MeasureTheory Set
open VPSP.P1FiniteDimensionalTubeJacobian
open VPSP.P1ThreeNormalGaussianMass
open VPSP.P1GaussianNormalProfile

noncomputable section

variable {G : Type*} [NormedAddCommGroup G]

abbrev FourCoordinate : Type := ℝ × ThreeNormalCoordinate

local instance : Measure.IsAddHaarMeasure volume (G := ThreeNormalCoordinate) :=
  Measure.prod.instIsAddHaarMeasure _ _

local instance : Measure.IsAddHaarMeasure volume (G := FourCoordinate) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- A literal one-tangent, three-normal coordinate tube. -/
def threeNormalTubeDomain (tangentSet : Set ℝ) (rho₁ rho₂ rho₃ : ℝ) :
    Set FourCoordinate :=
  tangentSet ×ˢ (Icc (-rho₁) rho₁ ×ˢ (Icc (-rho₂) rho₂ ×ˢ Icc (-rho₃) rho₃))

/-- An actual local COV/tube estimate with three independently controlled
normal directions.  Both the full ambient determinant and the actual
nonlinear residual survive in the statement. -/
theorem integralOn_threeNormalChartImage_le
    (chart : FourCoordinate → FourCoordinate)
    (derivative : FourCoordinate → FourCoordinate →L[ℝ] FourCoordinate)
    (ambient : FourCoordinate → ℝ) (tangential : ℝ → ℝ)
    (residual : ℝ → ThreeNormalCoordinate → G)
    (tangentSet : Set ℝ) (a₁ a₂ a₃ epsilon rho₁ rho₂ rho₃ : ℝ)
    (htangentSet : MeasurableSet tangentSet)
    (hderivative : ∀ z ∈ threeNormalTubeDomain tangentSet rho₁ rho₂ rho₃,
      HasFDerivWithinAt chart (derivative z)
        (threeNormalTubeDomain tangentSet rho₁ rho₂ rho₃) z)
    (hinjective : Set.InjOn chart (threeNormalTubeDomain tangentSet rho₁ rho₂ rho₃))
    (htangential : Integrable tangential volume)
    (htangential_nonneg : ∀ s, 0 ≤ tangential s)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hepsilon : 0 < epsilon)
    (hcoordinate_integrable : IntegrableOn (fun z : FourCoordinate =>
      |(derivative z).det| * ambient (chart z))
      (threeNormalTubeDomain tangentSet rho₁ rho₂ rho₃) volume)
    (hcoordinate_bound : ∀ s ∈ tangentSet, ∀ u ∈ Icc (-rho₁) rho₁,
      ∀ v ∈ Icc (-rho₂) rho₂, ∀ w ∈ Icc (-rho₃) rho₃,
      |(derivative (s, (u, (v, w)))).det| * ambient (chart (s, (u, (v, w)))) ≤
        tangential s *
          Real.exp (-(‖residual s (u, (v, w))‖ ^ 2) / (2 * epsilon ^ 2)))
    (hnormal_energy : ∀ s ∈ tangentSet, ∀ u ∈ Icc (-rho₁) rho₁,
      ∀ v ∈ Icc (-rho₂) rho₂, ∀ w ∈ Icc (-rho₃) rho₃,
      (a₁ / 2) ^ 2 * u ^ 2 + (a₂ / 2) ^ 2 * v ^ 2 +
        (a₃ / 2) ^ 2 * w ^ 2 ≤ ‖residual s (u, (v, w))‖ ^ 2) :
    ∫ x in chart '' threeNormalTubeDomain tangentSet rho₁ rho₂ rho₃, ambient x ∂volume ≤
      (∫ s : ℝ, tangential s ∂volume) *
        (((2 * Real.sqrt (2 * Real.pi) * epsilon) / a₁) *
          (((2 * Real.sqrt (2 * Real.pi) * epsilon) / a₂) *
            ((2 * Real.sqrt (2 * Real.pi) * epsilon) / a₃))) := by
  let tube : Set FourCoordinate := threeNormalTubeDomain tangentSet rho₁ rho₂ rho₃
  let b₁ : ℝ := (a₁ / 2) ^ 2 / (2 * epsilon ^ 2)
  let b₂ : ℝ := (a₂ / 2) ^ 2 / (2 * epsilon ^ 2)
  let b₃ : ℝ := (a₃ / 2) ^ 2 / (2 * epsilon ^ 2)
  have hb₁ : 0 < b₁ := by dsimp [b₁]; positivity
  have hb₂ : 0 < b₂ := by dsimp [b₂]; positivity
  have hb₃ : 0 < b₃ := by dsimp [b₃]; positivity
  have htube : MeasurableSet tube := htangentSet.prod
    (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
  have hnormal_integrable : Integrable (threeNormalGaussianProfile b₁ b₂ b₃) volume :=
    integrable_threeNormalGaussianProfile hb₁ hb₂ hb₃
  have hmajorant : Integrable (fun z : FourCoordinate =>
      tangential z.1 * threeNormalGaussianProfile b₁ b₂ b₃ z.2) volume := by
    rw [Measure.volume_eq_prod]
    exact htangential.mul_prod hnormal_integrable
  have hpointwise : ∀ z ∈ tube,
      |(derivative z).det| * ambient (chart z) ≤
        tangential z.1 * threeNormalGaussianProfile b₁ b₂ b₃ z.2 := by
    rintro ⟨s, u, v, w⟩ hz
    have hs : s ∈ tangentSet := hz.1
    have hu : u ∈ Icc (-rho₁) rho₁ := hz.2.1
    have hv : v ∈ Icc (-rho₂) rho₂ := hz.2.2.1
    have hw : w ∈ Icc (-rho₃) rho₃ := hz.2.2.2
    have hlikelihood := gaussianLikelihood_le_of_threeNormalEnergyLower
      (residual s) a₁ a₂ a₃ epsilon (u, (v, w)) hepsilon
      (hnormal_energy s hs u hu v hv w hw)
    have hlikelihood' :
        Real.exp (-(‖residual s (u, (v, w))‖ ^ 2) / (2 * epsilon ^ 2)) ≤
          threeNormalGaussianProfile b₁ b₂ b₃ (u, (v, w)) := by
      simpa [b₁, b₂, b₃] using hlikelihood
    calc
      |(derivative (s, (u, (v, w)))).det| * ambient (chart (s, (u, (v, w)))) ≤
          tangential s *
            Real.exp (-(‖residual s (u, (v, w))‖ ^ 2) / (2 * epsilon ^ 2)) :=
        hcoordinate_bound s hs u hu v hv w hw
      _ ≤ tangential s * threeNormalGaussianProfile b₁ b₂ b₃ (u, (v, w)) :=
        mul_le_mul_of_nonneg_left hlikelihood' (htangential_nonneg s)
  calc
    ∫ x in chart '' tube, ambient x ∂volume =
        ∫ z in tube, |(derivative z).det| * ambient (chart z) ∂volume := by
      exact VPSP.P1FiniteDimensionalTubeJacobian.integralOn_image_eq_integralOn_abs_det_fderiv_mul
        chart derivative tube htube (by simpa [tube] using hderivative)
          (by simpa [tube] using hinjective) ambient
    _ ≤ ∫ z in tube, tangential z.1 * threeNormalGaussianProfile b₁ b₂ b₃ z.2 ∂volume := by
      exact setIntegral_mono_on hcoordinate_integrable hmajorant.integrableOn htube hpointwise
    _ ≤ ∫ z : FourCoordinate, tangential z.1 * threeNormalGaussianProfile b₁ b₂ b₃ z.2 ∂volume := by
      apply setIntegral_le_integral hmajorant
      exact ae_of_all volume fun z =>
        mul_nonneg (htangential_nonneg z.1)
          (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))
    _ = (∫ s : ℝ, tangential s ∂volume) *
        (∫ n : ThreeNormalCoordinate, threeNormalGaussianProfile b₁ b₂ b₃ n ∂volume) := by
      rw [Measure.volume_eq_prod]
      simpa using (integral_prod_mul (μ := volume) (ν := volume)
        tangential (threeNormalGaussianProfile b₁ b₂ b₃))
    _ = (∫ s : ℝ, tangential s ∂volume) *
        (Real.sqrt (Real.pi / b₁) *
          (Real.sqrt (Real.pi / b₂) * Real.sqrt (Real.pi / b₃))) := by
      rw [integral_threeNormalGaussianProfile b₁ b₂ b₃]
    _ = (∫ s : ℝ, tangential s ∂volume) *
        (((2 * Real.sqrt (2 * Real.pi) * epsilon) / a₁) *
          (((2 * Real.sqrt (2 * Real.pi) * epsilon) / a₂) *
            ((2 * Real.sqrt (2 * Real.pi) * epsilon) / a₃))) := by
      rw [show b₁ = (a₁ / 2) ^ 2 / (2 * epsilon ^ 2) by rfl,
        show b₂ = (a₂ / 2) ^ 2 / (2 * epsilon ^ 2) by rfl,
        show b₃ = (a₃ / 2) ^ 2 / (2 * epsilon ^ 2) by rfl,
        gaussianMass_halfLinearScale ha₁ hepsilon,
        gaussianMass_halfLinearScale ha₂ hepsilon,
        gaussianMass_halfLinearScale ha₃ hepsilon]

end

end VPSP.P1FourVariableThreeNormalTube

#print axioms VPSP.P1FourVariableThreeNormalTube.integralOn_threeNormalChartImage_le
