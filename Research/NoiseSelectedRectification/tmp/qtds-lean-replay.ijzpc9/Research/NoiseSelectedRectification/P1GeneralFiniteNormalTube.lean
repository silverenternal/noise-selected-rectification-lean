import Research.NoiseSelectedRectification.P1FiniteDimensionalTubeJacobian
import Research.NoiseSelectedRectification.P1FiniteNormalAnisotropicQuadraticEnvelope
import Research.NoiseSelectedRectification.P1GaussianNormalProfile

/-!
# Arbitrary tangent-by-normal finite-dimensional tube bounds

Unlike the earlier one-tangent-coordinate presentation, this module keeps an
arbitrary finite tangential rank `p` and arbitrary finite normal rank `q`.
It proves the local square-chart/COV estimate with the actual nonlinear
residual and every normal scale visible.  It remains a local chart theorem;
constructing such charts from a nonlinear clean fibre is intentionally not
assumed away.
-/

namespace VPSP.P1GeneralFiniteNormalTube

open MeasureTheory Set
open scoped BigOperators
open VPSP.P1FiniteDimensionalTubeJacobian
open VPSP.P1FiniteNormalGaussianMass
open VPSP.P1FiniteNormalAnisotropicQuadraticEnvelope
open VPSP.P1GaussianNormalProfile

noncomputable section

variable {G : Type*} [NormedAddCommGroup G]

abbrev FiniteTangentCoordinate (p : ℕ) : Type := Fin p → ℝ
abbrev GeneralFiniteNormalCoordinate (p q : ℕ) : Type :=
  FiniteTangentCoordinate p × FiniteNormalCoordinate q

local instance finiteTangentVolume (p : ℕ) :
    Measure.IsAddHaarMeasure volume (G := FiniteTangentCoordinate p) :=
  isAddHaarMeasure_volume_pi (Fin p)

local instance finiteNormalVolume (q : ℕ) :
    Measure.IsAddHaarMeasure volume (G := FiniteNormalCoordinate q) :=
  isAddHaarMeasure_volume_pi (Fin q)

local instance generalFiniteNormalVolume (p q : ℕ) :
    Measure.IsAddHaarMeasure volume (G := GeneralFiniteNormalCoordinate p q) :=
  Measure.prod.instIsAddHaarMeasure _ _

def generalFiniteNormalDomain {p q : ℕ}
    (tangentSet : Set (FiniteTangentCoordinate p))
    (normalSet : Set (FiniteNormalCoordinate q)) :
    Set (GeneralFiniteNormalCoordinate p q) :=
  tangentSet ×ˢ normalSet

/-- The genuine local arbitrary-dimension tube estimate.  The chart lives in
the full finite ambient coordinate space; `a` contains the individual normal
scales, while `tangential` may be any nonnegative integrable weight. -/
theorem integralOn_generalFiniteNormalChartImage_le
    {p q : ℕ}
    (chart : GeneralFiniteNormalCoordinate p q → GeneralFiniteNormalCoordinate p q)
    (derivative : GeneralFiniteNormalCoordinate p q →
      GeneralFiniteNormalCoordinate p q →L[ℝ] GeneralFiniteNormalCoordinate p q)
    (ambient : GeneralFiniteNormalCoordinate p q → ℝ)
    (tangential : FiniteTangentCoordinate p → ℝ)
    (residual : FiniteTangentCoordinate p → FiniteNormalCoordinate q → G)
    (tangentSet : Set (FiniteTangentCoordinate p))
    (normalSet : Set (FiniteNormalCoordinate q))
    (a : Fin q → ℝ) (epsilon : ℝ)
    (htangentSet : MeasurableSet tangentSet) (hnormalSet : MeasurableSet normalSet)
    (hderivative : ∀ z ∈ generalFiniteNormalDomain tangentSet normalSet,
      HasFDerivWithinAt chart (derivative z)
        (generalFiniteNormalDomain tangentSet normalSet) z)
    (hinjective : Set.InjOn chart (generalFiniteNormalDomain tangentSet normalSet))
    (htangential : Integrable tangential volume)
    (htangential_nonneg : ∀ s, 0 ≤ tangential s)
    (ha : ∀ i, 0 < a i) (hepsilon : 0 < epsilon)
    (hcoordinate_integrable : IntegrableOn (fun z : GeneralFiniteNormalCoordinate p q =>
      |(derivative z).det| * ambient (chart z))
      (generalFiniteNormalDomain tangentSet normalSet) volume)
    (hcoordinate_bound : ∀ s ∈ tangentSet, ∀ n ∈ normalSet,
      |(derivative (s, n)).det| * ambient (chart (s, n)) ≤
        tangential s * Real.exp (-(‖residual s n‖ ^ 2) / (2 * epsilon ^ 2)))
    (hnormal_energy : ∀ s ∈ tangentSet, ∀ n ∈ normalSet,
      ∑ i, (a i / 2) ^ 2 * n i ^ 2 ≤ ‖residual s n‖ ^ 2) :
    ∫ x in chart '' generalFiniteNormalDomain tangentSet normalSet, ambient x ∂volume ≤
      (∫ s : FiniteTangentCoordinate p, tangential s ∂volume) *
        ∏ i, (2 * Real.sqrt (2 * Real.pi) * epsilon) / a i := by
  let tube : Set (GeneralFiniteNormalCoordinate p q) :=
    generalFiniteNormalDomain tangentSet normalSet
  let b : Fin q → ℝ := fun i => (a i / 2) ^ 2 / (2 * epsilon ^ 2)
  have hb : ∀ i, 0 < b i := by
    intro i
    dsimp [b]
    exact div_pos
      (sq_pos_of_pos (div_pos (ha i) (by norm_num)))
      (by positivity)
  have htube : MeasurableSet tube := htangentSet.prod hnormalSet
  have hnormal_integrable : Integrable (finiteNormalGaussianProfile b) volume :=
    integrable_finiteNormalGaussianProfile hb
  have hmajorant : Integrable (fun z : GeneralFiniteNormalCoordinate p q =>
      tangential z.1 * finiteNormalGaussianProfile b z.2) volume := by
    rw [Measure.volume_eq_prod]
    exact htangential.mul_prod hnormal_integrable
  have hpointwise : ∀ z ∈ tube,
      |(derivative z).det| * ambient (chart z) ≤
        tangential z.1 * finiteNormalGaussianProfile b z.2 := by
    rintro ⟨s, n⟩ hz
    have hs : s ∈ tangentSet := hz.1
    have hn : n ∈ normalSet := hz.2
    have hlikelihood := gaussianLikelihood_le_of_finiteNormalEnergyLower
      (residual s) a epsilon n hepsilon (hnormal_energy s hs n hn)
    have hlikelihood' :
        Real.exp (-(‖residual s n‖ ^ 2) / (2 * epsilon ^ 2)) ≤
          finiteNormalGaussianProfile b n := by
      simpa [b] using hlikelihood
    calc
      |(derivative (s, n)).det| * ambient (chart (s, n)) ≤
          tangential s * Real.exp (-(‖residual s n‖ ^ 2) / (2 * epsilon ^ 2)) :=
        hcoordinate_bound s hs n hn
      _ ≤ tangential s * finiteNormalGaussianProfile b n :=
        mul_le_mul_of_nonneg_left hlikelihood' (htangential_nonneg s)
  calc
    ∫ x in chart '' tube, ambient x ∂volume =
        ∫ z in tube, |(derivative z).det| * ambient (chart z) ∂volume := by
      exact integralOn_image_eq_integralOn_abs_det_fderiv_mul
        chart derivative tube htube (by simpa [tube] using hderivative)
          (by simpa [tube] using hinjective) ambient
    _ ≤ ∫ z in tube, tangential z.1 * finiteNormalGaussianProfile b z.2 ∂volume := by
      exact setIntegral_mono_on hcoordinate_integrable hmajorant.integrableOn htube hpointwise
    _ ≤ ∫ z : GeneralFiniteNormalCoordinate p q,
        tangential z.1 * finiteNormalGaussianProfile b z.2 ∂volume := by
      apply setIntegral_le_integral hmajorant
      exact ae_of_all volume fun z =>
        mul_nonneg (htangential_nonneg z.1)
          (Finset.prod_nonneg fun i _ => Real.exp_nonneg _)
    _ = (∫ s : FiniteTangentCoordinate p, tangential s ∂volume) *
        (∫ n : FiniteNormalCoordinate q, finiteNormalGaussianProfile b n ∂volume) := by
      rw [Measure.volume_eq_prod]
      simpa using (integral_prod_mul (μ := volume) (ν := volume)
        tangential (finiteNormalGaussianProfile b))
    _ = (∫ s : FiniteTangentCoordinate p, tangential s ∂volume) *
        (∏ i, Real.sqrt (Real.pi / b i)) := by
      rw [integral_finiteNormalGaussianProfile b]
    _ = (∫ s : FiniteTangentCoordinate p, tangential s ∂volume) *
        ∏ i, (2 * Real.sqrt (2 * Real.pi) * epsilon) / a i := by
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [show b i = (a i / 2) ^ 2 / (2 * epsilon ^ 2) by rfl,
        gaussianMass_halfLinearScale (ha i) hepsilon]

/-- The same arbitrary tangent-by-normal theorem with normal energy derived
from an anisotropic linear normal form and a genuine quadratic remainder. -/
theorem integralOn_generalFiniteNormalChartImage_le_of_anisotropicQuadraticNormalForm
    {p q : ℕ}
    (chart : GeneralFiniteNormalCoordinate p q → GeneralFiniteNormalCoordinate p q)
    (derivative : GeneralFiniteNormalCoordinate p q →
      GeneralFiniteNormalCoordinate p q →L[ℝ] GeneralFiniteNormalCoordinate p q)
    (ambient : GeneralFiniteNormalCoordinate p q → ℝ)
    (tangential : FiniteTangentCoordinate p → ℝ)
    (residual linearPart : FiniteTangentCoordinate p → FiniteNormalCoordinate q → G)
    (tangentSet : Set (FiniteTangentCoordinate p))
    (normalSet : Set (FiniteNormalCoordinate q))
    (a : Fin q → ℝ) (aFloor L epsilon : ℝ)
    (htangentSet : MeasurableSet tangentSet) (hnormalSet : MeasurableSet normalSet)
    (hderivative : ∀ z ∈ generalFiniteNormalDomain tangentSet normalSet,
      HasFDerivWithinAt chart (derivative z)
        (generalFiniteNormalDomain tangentSet normalSet) z)
    (hinjective : Set.InjOn chart (generalFiniteNormalDomain tangentSet normalSet))
    (htangential : Integrable tangential volume)
    (htangential_nonneg : ∀ s, 0 ≤ tangential s)
    (haFloor : 0 < aFloor) (hfloor : ∀ i, aFloor ≤ a i) (hL : 0 ≤ L)
    (hepsilon : 0 < epsilon)
    (hcoordinate_integrable : IntegrableOn (fun z : GeneralFiniteNormalCoordinate p q =>
      |(derivative z).det| * ambient (chart z))
      (generalFiniteNormalDomain tangentSet normalSet) volume)
    (hcoordinate_bound : ∀ s ∈ tangentSet, ∀ n ∈ normalSet,
      |(derivative (s, n)).det| * ambient (chart (s, n)) ≤
        tangential s * Real.exp (-(‖residual s n‖ ^ 2) / (2 * epsilon ^ 2)))
    (hlinear : ∀ s ∈ tangentSet, ∀ n ∈ normalSet,
      Real.sqrt (finiteWeightedNormalEnergy a n) ≤ ‖linearPart s n‖)
    (hremainder : ∀ s ∈ tangentSet, ∀ n ∈ normalSet,
      ‖residual s n - linearPart s n‖ ≤ L * (∑ i, n i ^ 2))
    (hwindow : ∀ n ∈ normalSet,
      Real.sqrt (∑ i, n i ^ 2) ≤ aFloor / (2 * (L + 1))) :
    ∫ x in chart '' generalFiniteNormalDomain tangentSet normalSet, ambient x ∂volume ≤
      (∫ s : FiniteTangentCoordinate p, tangential s ∂volume) *
        ∏ i, (2 * Real.sqrt (2 * Real.pi) * epsilon) / a i := by
  apply integralOn_generalFiniteNormalChartImage_le chart derivative ambient tangential residual
    tangentSet normalSet a epsilon htangentSet hnormalSet hderivative hinjective
      htangential htangential_nonneg
      (fun i => lt_of_lt_of_le haFloor (hfloor i)) hepsilon
      hcoordinate_integrable hcoordinate_bound
  intro s hs n hn
  exact anisotropic_energy_lower_of_linear_scale_and_quadratic_remainder
    (residual s) (linearPart s) a aFloor L n haFloor hfloor hL
      (hlinear s hs n hn) (hremainder s hs n hn) (hwindow n hn)

end

end VPSP.P1GeneralFiniteNormalTube

#print axioms VPSP.P1GeneralFiniteNormalTube.integralOn_generalFiniteNormalChartImage_le
#print axioms VPSP.P1GeneralFiniteNormalTube.integralOn_generalFiniteNormalChartImage_le_of_anisotropicQuadraticNormalForm
