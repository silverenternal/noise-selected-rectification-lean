import Research.NoiseSelectedRectification.P1FiniteDimensionalTubeJacobian
import Research.NoiseSelectedRectification.P1FiniteNormalQuadraticEnvelope
import Research.NoiseSelectedRectification.P1FiniteNormalAnisotropicQuadraticEnvelope

/-!
# Arbitrary finite-codimension local tube bound

This is the rank-generic local change-of-variables leg of P1.  A square
ambient chart with one tangential coordinate and any finite number of normal
coordinates is controlled by the full determinant times a genuine nonlinear
residual-energy lower bound.  The resulting mass has the exact product
Gaussian normal factor.

The theorem intentionally takes the chart and its normal-frame energy bound
as hypotheses.  It is not a claim that every clean fibre already provides
such a measurable atlas, nor that the frame has been derived from a
rectangular differential.  Those are the remaining normal-bundle/coarea
obligations in O2.
-/

namespace VPSP.P1FiniteNormalTube

open MeasureTheory Set
open scoped BigOperators
open VPSP.P1FiniteDimensionalTubeJacobian
open VPSP.P1FiniteNormalGaussianMass
open VPSP.P1GaussianNormalProfile
open VPSP.P1FiniteNormalQuadraticEnvelope
open VPSP.P1FiniteNormalAnisotropicQuadraticEnvelope

noncomputable section

variable {G : Type*} [NormedAddCommGroup G]

/-- One tangential coordinate followed by an arbitrary finite normal frame. -/
abbrev FiniteNormalTubeCoordinate (q : ℕ) : Type := ℝ × FiniteNormalCoordinate q

local instance finiteNormalVolume (q : ℕ) :
    Measure.IsAddHaarMeasure volume (G := FiniteNormalCoordinate q) :=
  isAddHaarMeasure_volume_pi (Fin q)

local instance finiteNormalTubeVolume (q : ℕ) :
    Measure.IsAddHaarMeasure volume (G := FiniteNormalTubeCoordinate q) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- A literal tangent-by-normal coordinate domain.  The normal set is not
forced to be a box, so it can encode a certified chart-dependent window. -/
def finiteNormalTubeDomain {q : ℕ} (tangentSet : Set ℝ)
    (normalSet : Set (FiniteNormalCoordinate q)) : Set (FiniteNormalTubeCoordinate q) :=
  tangentSet ×ˢ normalSet

/-- **Arbitrary finite-codimension local tube estimate.**  The full ambient
Jacobian remains in the coordinate likelihood, while each normal scale is
visible in the conclusion.  Consequently neither a product Gram factor nor
a supplied envelope can conceal a degenerate normal direction. -/
theorem integralOn_finiteNormalChartImage_le
    {q : ℕ}
    (chart : FiniteNormalTubeCoordinate q → FiniteNormalTubeCoordinate q)
    (derivative : FiniteNormalTubeCoordinate q →
      FiniteNormalTubeCoordinate q →L[ℝ] FiniteNormalTubeCoordinate q)
    (ambient : FiniteNormalTubeCoordinate q → ℝ) (tangential : ℝ → ℝ)
    (residual : ℝ → FiniteNormalCoordinate q → G)
    (tangentSet : Set ℝ) (normalSet : Set (FiniteNormalCoordinate q))
    (a : Fin q → ℝ) (epsilon : ℝ)
    (htangentSet : MeasurableSet tangentSet) (hnormalSet : MeasurableSet normalSet)
    (hderivative : ∀ z ∈ finiteNormalTubeDomain tangentSet normalSet,
      HasFDerivWithinAt chart (derivative z)
        (finiteNormalTubeDomain tangentSet normalSet) z)
    (hinjective : Set.InjOn chart (finiteNormalTubeDomain tangentSet normalSet))
    (htangential : Integrable tangential volume)
    (htangential_nonneg : ∀ s, 0 ≤ tangential s)
    (ha : ∀ i, 0 < a i) (hepsilon : 0 < epsilon)
    (hcoordinate_integrable : IntegrableOn (fun z : FiniteNormalTubeCoordinate q =>
      |(derivative z).det| * ambient (chart z))
      (finiteNormalTubeDomain tangentSet normalSet) volume)
    (hcoordinate_bound : ∀ s ∈ tangentSet, ∀ n ∈ normalSet,
      |(derivative (s, n)).det| * ambient (chart (s, n)) ≤
        tangential s *
          Real.exp (-(‖residual s n‖ ^ 2) / (2 * epsilon ^ 2)))
    (hnormal_energy : ∀ s ∈ tangentSet, ∀ n ∈ normalSet,
      ∑ i, (a i / 2) ^ 2 * n i ^ 2 ≤ ‖residual s n‖ ^ 2) :
    ∫ x in chart '' finiteNormalTubeDomain tangentSet normalSet, ambient x ∂volume ≤
      (∫ s : ℝ, tangential s ∂volume) *
        ∏ i, (2 * Real.sqrt (2 * Real.pi) * epsilon) / a i := by
  let tube : Set (FiniteNormalTubeCoordinate q) := finiteNormalTubeDomain tangentSet normalSet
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
  have hmajorant : Integrable (fun z : FiniteNormalTubeCoordinate q =>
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
      exact VPSP.P1FiniteDimensionalTubeJacobian.integralOn_image_eq_integralOn_abs_det_fderiv_mul
        chart derivative tube htube (by simpa [tube] using hderivative)
          (by simpa [tube] using hinjective) ambient
    _ ≤ ∫ z in tube, tangential z.1 * finiteNormalGaussianProfile b z.2 ∂volume := by
      exact setIntegral_mono_on hcoordinate_integrable hmajorant.integrableOn htube hpointwise
    _ ≤ ∫ z : FiniteNormalTubeCoordinate q,
        tangential z.1 * finiteNormalGaussianProfile b z.2 ∂volume := by
      apply setIntegral_le_integral hmajorant
      exact ae_of_all volume fun z =>
        mul_nonneg (htangential_nonneg z.1)
          (Finset.prod_nonneg fun i _ => Real.exp_nonneg _)
    _ = (∫ s : ℝ, tangential s ∂volume) *
        (∫ n : FiniteNormalCoordinate q, finiteNormalGaussianProfile b n ∂volume) := by
      rw [Measure.volume_eq_prod]
      simpa using (integral_prod_mul (μ := volume) (ν := volume)
        tangential (finiteNormalGaussianProfile b))
    _ = (∫ s : ℝ, tangential s ∂volume) *
        (∏ i, Real.sqrt (Real.pi / b i)) := by
      rw [integral_finiteNormalGaussianProfile b]
    _ = (∫ s : ℝ, tangential s ∂volume) *
        ∏ i, (2 * Real.sqrt (2 * Real.pi) * epsilon) / a i := by
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [show b i = (a i / 2) ^ 2 / (2 * epsilon ^ 2) by rfl,
        gaussianMass_halfLinearScale (ha i) hepsilon]

/-- The arbitrary finite-codimension tube theorem with the nonlinear normal
energy bound *derived* from a linear frame and quadratic remainder.  This is
the strongest current local P1 result: all residual estimates concern the
actual nonlinear map, and all dimensions are finite but arbitrary.  A global
P1 theorem still has to construct and sum such charts from a nonproper clean
fibre. -/
theorem integralOn_finiteNormalChartImage_le_of_quadraticNormalForm
    {q : ℕ}
    (chart : FiniteNormalTubeCoordinate q → FiniteNormalTubeCoordinate q)
    (derivative : FiniteNormalTubeCoordinate q →
      FiniteNormalTubeCoordinate q →L[ℝ] FiniteNormalTubeCoordinate q)
    (ambient : FiniteNormalTubeCoordinate q → ℝ) (tangential : ℝ → ℝ)
    (residual linearPart : ℝ → FiniteNormalCoordinate q → G)
    (tangentSet : Set ℝ) (normalSet : Set (FiniteNormalCoordinate q))
    (a L epsilon : ℝ)
    (htangentSet : MeasurableSet tangentSet) (hnormalSet : MeasurableSet normalSet)
    (hderivative : ∀ z ∈ finiteNormalTubeDomain tangentSet normalSet,
      HasFDerivWithinAt chart (derivative z)
        (finiteNormalTubeDomain tangentSet normalSet) z)
    (hinjective : Set.InjOn chart (finiteNormalTubeDomain tangentSet normalSet))
    (htangential : Integrable tangential volume)
    (htangential_nonneg : ∀ s, 0 ≤ tangential s)
    (ha : 0 < a) (hL : 0 ≤ L) (hepsilon : 0 < epsilon)
    (hcoordinate_integrable : IntegrableOn (fun z : FiniteNormalTubeCoordinate q =>
      |(derivative z).det| * ambient (chart z))
      (finiteNormalTubeDomain tangentSet normalSet) volume)
    (hcoordinate_bound : ∀ s ∈ tangentSet, ∀ n ∈ normalSet,
      |(derivative (s, n)).det| * ambient (chart (s, n)) ≤
        tangential s *
          Real.exp (-(‖residual s n‖ ^ 2) / (2 * epsilon ^ 2)))
    (hlinear : ∀ s ∈ tangentSet, ∀ n ∈ normalSet,
      a * Real.sqrt (finiteNormalEnergy n) ≤ ‖linearPart s n‖)
    (hremainder : ∀ s ∈ tangentSet, ∀ n ∈ normalSet,
      ‖residual s n - linearPart s n‖ ≤ L * finiteNormalEnergy n)
    (hwindow : ∀ n ∈ normalSet,
      Real.sqrt (finiteNormalEnergy n) ≤ a / (2 * (L + 1))) :
    ∫ x in chart '' finiteNormalTubeDomain tangentSet normalSet, ambient x ∂volume ≤
      (∫ s : ℝ, tangential s ∂volume) *
        ∏ _ : Fin q, (2 * Real.sqrt (2 * Real.pi) * epsilon) / a := by
  apply integralOn_finiteNormalChartImage_le chart derivative ambient tangential residual
    tangentSet normalSet (fun _ : Fin q => a) epsilon htangentSet hnormalSet
    hderivative hinjective htangential htangential_nonneg (fun _ => ha) hepsilon
    hcoordinate_integrable hcoordinate_bound
  intro s hs n hn
  simpa only using finiteNormal_energy_lower_of_linear_scale_and_quadratic_remainder
    (residual s) (linearPart s) a L n ha hL (hlinear s hs n hn)
      (hremainder s hs n hn) (hwindow n hn)

/-- The rank-generic tube estimate with a genuinely anisotropic linear normal
form.  `aFloor` is used only to keep the quadratic remainder inside a valid
normal window; the conclusion retains the product of all individual frame
scales.  This rules out the invalid replacement of the Gram factor by a power
of the smallest singular scale at this local stage. -/
theorem integralOn_finiteNormalChartImage_le_of_anisotropicQuadraticNormalForm
    {q : ℕ}
    (chart : FiniteNormalTubeCoordinate q → FiniteNormalTubeCoordinate q)
    (derivative : FiniteNormalTubeCoordinate q →
      FiniteNormalTubeCoordinate q →L[ℝ] FiniteNormalTubeCoordinate q)
    (ambient : FiniteNormalTubeCoordinate q → ℝ) (tangential : ℝ → ℝ)
    (residual linearPart : ℝ → FiniteNormalCoordinate q → G)
    (tangentSet : Set ℝ) (normalSet : Set (FiniteNormalCoordinate q))
    (a : Fin q → ℝ) (aFloor L epsilon : ℝ)
    (htangentSet : MeasurableSet tangentSet) (hnormalSet : MeasurableSet normalSet)
    (hderivative : ∀ z ∈ finiteNormalTubeDomain tangentSet normalSet,
      HasFDerivWithinAt chart (derivative z)
        (finiteNormalTubeDomain tangentSet normalSet) z)
    (hinjective : Set.InjOn chart (finiteNormalTubeDomain tangentSet normalSet))
    (htangential : Integrable tangential volume)
    (htangential_nonneg : ∀ s, 0 ≤ tangential s)
    (haFloor : 0 < aFloor) (hfloor : ∀ i, aFloor ≤ a i) (hL : 0 ≤ L)
    (hepsilon : 0 < epsilon)
    (hcoordinate_integrable : IntegrableOn (fun z : FiniteNormalTubeCoordinate q =>
      |(derivative z).det| * ambient (chart z))
      (finiteNormalTubeDomain tangentSet normalSet) volume)
    (hcoordinate_bound : ∀ s ∈ tangentSet, ∀ n ∈ normalSet,
      |(derivative (s, n)).det| * ambient (chart (s, n)) ≤
        tangential s *
          Real.exp (-(‖residual s n‖ ^ 2) / (2 * epsilon ^ 2)))
    (hlinear : ∀ s ∈ tangentSet, ∀ n ∈ normalSet,
      Real.sqrt (finiteWeightedNormalEnergy a n) ≤ ‖linearPart s n‖)
    (hremainder : ∀ s ∈ tangentSet, ∀ n ∈ normalSet,
      ‖residual s n - linearPart s n‖ ≤ L * (∑ i, n i ^ 2))
    (hwindow : ∀ n ∈ normalSet,
      Real.sqrt (∑ i, n i ^ 2) ≤ aFloor / (2 * (L + 1))) :
    ∫ x in chart '' finiteNormalTubeDomain tangentSet normalSet, ambient x ∂volume ≤
      (∫ s : ℝ, tangential s ∂volume) *
        ∏ i, (2 * Real.sqrt (2 * Real.pi) * epsilon) / a i := by
  apply integralOn_finiteNormalChartImage_le chart derivative ambient tangential residual
    tangentSet normalSet a epsilon htangentSet hnormalSet hderivative hinjective
      htangential htangential_nonneg
      (fun i => lt_of_lt_of_le haFloor (hfloor i)) hepsilon
      hcoordinate_integrable hcoordinate_bound
  intro s hs n hn
  exact anisotropic_energy_lower_of_linear_scale_and_quadratic_remainder
    (residual s) (linearPart s) a aFloor L n haFloor hfloor hL
      (hlinear s hs n hn) (hremainder s hs n hn) (hwindow n hn)

end

end VPSP.P1FiniteNormalTube

#print axioms VPSP.P1FiniteNormalTube.integralOn_finiteNormalChartImage_le
#print axioms VPSP.P1FiniteNormalTube.integralOn_finiteNormalChartImage_le_of_quadraticNormalForm
#print axioms VPSP.P1FiniteNormalTube.integralOn_finiteNormalChartImage_le_of_anisotropicQuadraticNormalForm
