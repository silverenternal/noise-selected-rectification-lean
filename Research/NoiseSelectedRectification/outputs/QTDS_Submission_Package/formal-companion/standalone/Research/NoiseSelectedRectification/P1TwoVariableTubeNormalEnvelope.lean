import Research.NoiseSelectedRectification.P1OneDimensionalNormalMass
import Research.NoiseSelectedRectification.P1TwoVariableTubeJacobian

/-!
# Local two-variable Gaussian tube bound from an actual residual

This is the analytic chart bridge needed by P1 before any countable assembly.
On one measurable, injective tangent--normal tube, it combines an actual
Fréchet-Jacobian change of variables, a true nonlinear normal-residual lower
bound, and an integrable tangential weight.  The resulting mass bound retains
the exact `O(epsilon / a)` normal factor.  It does **not** assume a summable
chart envelope, create a tube atlas, or assert a posterior limit.
-/

namespace VPSP.P1TwoVariableTubeNormalEnvelope

open MeasureTheory Set
open VPSP.P1GaussianNormalProfile
open VPSP.P1IntrinsicTubeBudget
open VPSP.P1OneDimensionalNormalMass
open VPSP.P1TwoVariableTubeJacobian

noncomputable section

variable {G : Type*} [NormedAddCommGroup G]

/-- One actual tangent--normal chart has an explicit Gaussian tube-mass
bound.  The left hand side is the ambient likelihood over the literal chart
image; its coordinate density includes `|det D chart|`.  Thus a caller must
prove the geometric/Jacobian and prior-weighted tangential estimate rather
than silently replacing it by a formal normal profile. -/
theorem integralOn_chartImage_le_of_actual_normalLower
    (chart : ℝ × ℝ → ℝ × ℝ)
    (derivative : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (ambient : ℝ × ℝ → ℝ) (tangential : ℝ → ℝ)
    (residual : ℝ → ℝ → G) (a epsilon rho : ℝ)
    (hderivative : ∀ z ∈ (univ ×ˢ Icc (-rho) rho),
      HasFDerivWithinAt chart (derivative z) (univ ×ˢ Icc (-rho) rho) z)
    (hinjective : Set.InjOn chart (univ ×ˢ Icc (-rho) rho))
    (htangential : Integrable tangential volume)
    (htangential_nonneg : ∀ s, 0 ≤ tangential s)
    (ha : 0 < a) (hepsilon : 0 < epsilon)
    (hcoordinate_integrable : IntegrableOn (fun z : ℝ × ℝ =>
      |(derivative z).det| * ambient (chart z)) (univ ×ˢ Icc (-rho) rho) volume)
    (hcoordinate_bound : ∀ s h, h ∈ Icc (-rho) rho →
      |(derivative (s, h)).det| * ambient (chart (s, h)) ≤
        tangential s * Real.exp (-(‖residual s h‖ ^ 2) / (2 * epsilon ^ 2)))
    (hnormal_lower : ∀ s h, |h| ≤ rho → (a / 2) * |h| ≤ ‖residual s h‖) :
    ∫ x in chart '' (univ ×ˢ Icc (-rho) rho), ambient x ∂volume ≤
      (∫ s : ℝ, tangential s ∂volume) *
        ((2 * Real.sqrt (2 * Real.pi) * epsilon) / a) := by
  let tube : Set (ℝ × ℝ) := univ ×ˢ Icc (-rho) rho
  let b : ℝ := (a / 2) ^ 2 / (2 * epsilon ^ 2)
  have htube : MeasurableSet tube := MeasurableSet.univ.prod measurableSet_Icc
  have hb : 0 < b := by
    dsimp [b]
    positivity
  have hnormal_integrable : Integrable (fun h : ℝ => Real.exp (-b * h ^ 2)) volume :=
    integrable_exp_neg_mul_sq hb
  have hmajorant : Integrable (fun z : ℝ × ℝ =>
      tangential z.1 * Real.exp (-b * z.2 ^ 2)) volume := by
    rw [Measure.volume_eq_prod]
    exact htangential.mul_prod hnormal_integrable
  have hpointwise : ∀ z ∈ tube,
      |(derivative z).det| * ambient (chart z) ≤
        tangential z.1 * Real.exp (-b * z.2 ^ 2) := by
    rintro ⟨s, h⟩ hz
    have hmember : h ∈ Icc (-rho) rho := hz.2
    have habs : |h| ≤ rho := abs_le.mpr hmember
    have hnormal := gaussianLikelihood_le_of_normalLower
      (residual s) a epsilon h ha hepsilon (hnormal_lower s h habs)
    have hnormal' :
        Real.exp (-(‖residual s h‖ ^ 2) / (2 * epsilon ^ 2)) ≤
          Real.exp (-b * h ^ 2) := by
      calc
        Real.exp (-(‖residual s h‖ ^ 2) / (2 * epsilon ^ 2)) ≤
            Real.exp (-((a / 2) * |h|) ^ 2 / (2 * epsilon ^ 2)) := hnormal
        _ = Real.exp (-b * h ^ 2) := by
          congr 1
          dsimp [b]
          rw [mul_pow, sq_abs]
          ring
    calc
      |(derivative (s, h)).det| * ambient (chart (s, h)) ≤
          tangential s * Real.exp (-(‖residual s h‖ ^ 2) / (2 * epsilon ^ 2)) :=
        hcoordinate_bound s h hmember
      _ ≤ tangential s * Real.exp (-b * h ^ 2) :=
        mul_le_mul_of_nonneg_left hnormal' (htangential_nonneg s)
  calc
    ∫ x in chart '' tube, ambient x ∂volume =
        ∫ z in tube, |(derivative z).det| * ambient (chart z) ∂volume := by
      exact integralOn_image_eq_integralOn_abs_det_fderiv_mul chart derivative tube htube
        (by simpa [tube] using hderivative) (by simpa [tube] using hinjective) ambient
    _ ≤ ∫ z in tube, tangential z.1 * Real.exp (-b * z.2 ^ 2) ∂volume := by
      exact setIntegral_mono_on hcoordinate_integrable hmajorant.integrableOn htube hpointwise
    _ ≤ ∫ z : ℝ × ℝ, tangential z.1 * Real.exp (-b * z.2 ^ 2) ∂volume := by
      apply setIntegral_le_integral hmajorant
      exact ae_of_all volume fun z =>
        mul_nonneg (htangential_nonneg z.1) (Real.exp_nonneg _)
    _ = (∫ s : ℝ, tangential s ∂volume) *
        (∫ h : ℝ, Real.exp (-b * h ^ 2) ∂volume) := by
      simpa only [Measure.volume_eq_prod] using
        (integral_prod_mul (μ := volume) (ν := volume) tangential
          (fun h : ℝ => Real.exp (-b * h ^ 2)))
    _ = (∫ s : ℝ, tangential s ∂volume) * Real.sqrt (Real.pi / b) := by
      rw [integral_gaussian b]
    _ = (∫ s : ℝ, tangential s ∂volume) *
        ((2 * Real.sqrt (2 * Real.pi) * epsilon) / a) := by
      rw [gaussianMass_halfLinearScale ha hepsilon]

/-- The one-chart estimate in the exact normalization used by the P1
intrinsic tube budget.  The additional tangential-mass hypothesis is an
explicit geometric/measure-theoretic obligation: it is where a real tube
atlas must account for its radius, overlap, and weighted tangential volume.
Thus this theorem connects an actual local chart calculation to
`gaussianTubeBudget` without treating a chart-envelope series as primitive. -/
theorem integralOn_chartImage_le_gaussianTubeBudget
    (chart : ℝ × ℝ → ℝ × ℝ)
    (derivative : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (ambient : ℝ × ℝ → ℝ) (tangential : ℝ → ℝ)
    (residual : ℝ → ℝ → G) (geometry : GaussianTubeGeometry) (i : ℕ)
    (epsilon : ℝ)
    (hderivative : ∀ z ∈ (univ ×ˢ Icc (-geometry.normalRadius i)
      (geometry.normalRadius i)), HasFDerivWithinAt chart (derivative z)
        (univ ×ˢ Icc (-geometry.normalRadius i) (geometry.normalRadius i)) z)
    (hinjective : Set.InjOn chart (univ ×ˢ Icc (-geometry.normalRadius i)
      (geometry.normalRadius i)))
    (htangential : Integrable tangential volume)
    (htangential_nonneg : ∀ s, 0 ≤ tangential s)
    (hepsilon : 0 < epsilon)
    (hcoordinate_integrable : IntegrableOn (fun z : ℝ × ℝ =>
      |(derivative z).det| * ambient (chart z))
      (univ ×ˢ Icc (-geometry.normalRadius i) (geometry.normalRadius i)) volume)
    (hcoordinate_bound : ∀ s h, h ∈ Icc (-geometry.normalRadius i)
      (geometry.normalRadius i) →
      |(derivative (s, h)).det| * ambient (chart (s, h)) ≤
        tangential s * Real.exp (-(‖residual s h‖ ^ 2) / (2 * epsilon ^ 2)))
    (hnormal_lower : ∀ s h, |h| ≤ geometry.normalRadius i →
      (geometry.normalJacobianLower i / 2) * |h| ≤ ‖residual s h‖)
    (htangential_mass : ∫ s : ℝ, tangential s ∂volume ≤
      geometry.overlapMultiplicity i * geometry.weightedTangentialSize i /
        geometry.normalRadius i) :
    ∫ x in chart '' (univ ×ˢ Icc (-geometry.normalRadius i)
      (geometry.normalRadius i)), ambient x ∂volume ≤
      (2 * Real.sqrt (2 * Real.pi) * epsilon) * gaussianTubeBudget geometry i := by
  have hlocal := integralOn_chartImage_le_of_actual_normalLower
    chart derivative ambient tangential residual (geometry.normalJacobianLower i) epsilon
    (geometry.normalRadius i) hderivative hinjective htangential htangential_nonneg
    (geometry.normalJacobianLower_pos i) hepsilon hcoordinate_integrable
    hcoordinate_bound hnormal_lower
  have hfactor_nonneg : 0 ≤
      (2 * Real.sqrt (2 * Real.pi) * epsilon) / geometry.normalJacobianLower i := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hepsilon.le
    · exact (geometry.normalJacobianLower_pos i).le
  calc
    ∫ x in chart '' (univ ×ˢ Icc (-geometry.normalRadius i)
        (geometry.normalRadius i)), ambient x ∂volume ≤
        (∫ s : ℝ, tangential s ∂volume) *
          ((2 * Real.sqrt (2 * Real.pi) * epsilon) /
            geometry.normalJacobianLower i) := hlocal
    _ ≤ (geometry.overlapMultiplicity i * geometry.weightedTangentialSize i /
        geometry.normalRadius i) *
          ((2 * Real.sqrt (2 * Real.pi) * epsilon) /
            geometry.normalJacobianLower i) :=
      mul_le_mul_of_nonneg_right htangential_mass hfactor_nonneg
    _ = (2 * Real.sqrt (2 * Real.pi) * epsilon) * gaussianTubeBudget geometry i := by
      unfold gaussianTubeBudget
      field_simp [ne_of_gt (geometry.normalRadius_pos i),
        ne_of_gt (geometry.normalJacobianLower_pos i)]

/-- Restricted-tangent form of the true chart estimate.  Actual polar and
local manifold charts are injective only on a fundamental tangential domain,
not on all of `R`; this theorem keeps that measurable domain in the COV
hypotheses.  The caller may extend the tangential weight by zero outside the
domain, so the right-hand side still has the ordinary one-dimensional
integral without adding an artificial angular cover. -/
theorem integralOn_chartImage_le_of_actual_normalLower_on_tangentSet
    (chart : ℝ × ℝ → ℝ × ℝ)
    (derivative : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (ambient : ℝ × ℝ → ℝ) (tangential : ℝ → ℝ)
    (residual : ℝ → ℝ → G) (tangentSet : Set ℝ) (a epsilon rho : ℝ)
    (htangentSet : MeasurableSet tangentSet)
    (hderivative : ∀ z ∈ (tangentSet ×ˢ Icc (-rho) rho),
      HasFDerivWithinAt chart (derivative z) (tangentSet ×ˢ Icc (-rho) rho) z)
    (hinjective : Set.InjOn chart (tangentSet ×ˢ Icc (-rho) rho))
    (htangential : Integrable tangential volume)
    (htangential_nonneg : ∀ s, 0 ≤ tangential s)
    (ha : 0 < a) (hepsilon : 0 < epsilon)
    (hcoordinate_integrable : IntegrableOn (fun z : ℝ × ℝ =>
      |(derivative z).det| * ambient (chart z)) (tangentSet ×ˢ Icc (-rho) rho) volume)
    (hcoordinate_bound : ∀ s ∈ tangentSet, ∀ h ∈ Icc (-rho) rho,
      |(derivative (s, h)).det| * ambient (chart (s, h)) ≤
        tangential s * Real.exp (-(‖residual s h‖ ^ 2) / (2 * epsilon ^ 2)))
    (hnormal_lower : ∀ s ∈ tangentSet, ∀ h, |h| ≤ rho →
      (a / 2) * |h| ≤ ‖residual s h‖) :
    ∫ x in chart '' (tangentSet ×ˢ Icc (-rho) rho), ambient x ∂volume ≤
      (∫ s : ℝ, tangential s ∂volume) *
        ((2 * Real.sqrt (2 * Real.pi) * epsilon) / a) := by
  let tube : Set (ℝ × ℝ) := tangentSet ×ˢ Icc (-rho) rho
  let b : ℝ := (a / 2) ^ 2 / (2 * epsilon ^ 2)
  have htube : MeasurableSet tube := htangentSet.prod measurableSet_Icc
  have hb : 0 < b := by
    dsimp [b]
    positivity
  have hnormal_integrable : Integrable (fun h : ℝ => Real.exp (-b * h ^ 2)) volume :=
    integrable_exp_neg_mul_sq hb
  have hmajorant : Integrable (fun z : ℝ × ℝ =>
      tangential z.1 * Real.exp (-b * z.2 ^ 2)) volume := by
    rw [Measure.volume_eq_prod]
    exact htangential.mul_prod hnormal_integrable
  have hpointwise : ∀ z ∈ tube,
      |(derivative z).det| * ambient (chart z) ≤
        tangential z.1 * Real.exp (-b * z.2 ^ 2) := by
    rintro ⟨s, h⟩ hz
    have hs : s ∈ tangentSet := hz.1
    have hmember : h ∈ Icc (-rho) rho := hz.2
    have habs : |h| ≤ rho := abs_le.mpr hmember
    have hnormal := gaussianLikelihood_le_of_normalLower
      (residual s) a epsilon h ha hepsilon (hnormal_lower s hs h habs)
    have hnormal' :
        Real.exp (-(‖residual s h‖ ^ 2) / (2 * epsilon ^ 2)) ≤
          Real.exp (-b * h ^ 2) := by
      calc
        Real.exp (-(‖residual s h‖ ^ 2) / (2 * epsilon ^ 2)) ≤
            Real.exp (-((a / 2) * |h|) ^ 2 / (2 * epsilon ^ 2)) := hnormal
        _ = Real.exp (-b * h ^ 2) := by
          congr 1
          dsimp [b]
          rw [mul_pow, sq_abs]
          ring
    calc
      |(derivative (s, h)).det| * ambient (chart (s, h)) ≤
          tangential s * Real.exp (-(‖residual s h‖ ^ 2) / (2 * epsilon ^ 2)) :=
        hcoordinate_bound s hs h hmember
      _ ≤ tangential s * Real.exp (-b * h ^ 2) :=
        mul_le_mul_of_nonneg_left hnormal' (htangential_nonneg s)
  calc
    ∫ x in chart '' tube, ambient x ∂volume =
        ∫ z in tube, |(derivative z).det| * ambient (chart z) ∂volume := by
      exact integralOn_image_eq_integralOn_abs_det_fderiv_mul chart derivative tube htube
        (by simpa [tube] using hderivative) (by simpa [tube] using hinjective) ambient
    _ ≤ ∫ z in tube, tangential z.1 * Real.exp (-b * z.2 ^ 2) ∂volume := by
      exact setIntegral_mono_on hcoordinate_integrable hmajorant.integrableOn htube hpointwise
    _ ≤ ∫ z : ℝ × ℝ, tangential z.1 * Real.exp (-b * z.2 ^ 2) ∂volume := by
      apply setIntegral_le_integral hmajorant
      exact ae_of_all volume fun z =>
        mul_nonneg (htangential_nonneg z.1) (Real.exp_nonneg _)
    _ = (∫ s : ℝ, tangential s ∂volume) *
        (∫ h : ℝ, Real.exp (-b * h ^ 2) ∂volume) := by
      simpa only [Measure.volume_eq_prod] using
        (integral_prod_mul (μ := volume) (ν := volume) tangential
          (fun h : ℝ => Real.exp (-b * h ^ 2)))
    _ = (∫ s : ℝ, tangential s ∂volume) * Real.sqrt (Real.pi / b) := by
      rw [integral_gaussian b]
    _ = (∫ s : ℝ, tangential s ∂volume) *
        ((2 * Real.sqrt (2 * Real.pi) * epsilon) / a) := by
      rw [gaussianMass_halfLinearScale ha hepsilon]

/-- Budget-normalized restricted-tangent chart theorem.  This is the form
used by real angular fundamental domains in a countable atlas. -/
theorem integralOn_chartImage_le_gaussianTubeBudget_on_tangentSet
    (chart : ℝ × ℝ → ℝ × ℝ)
    (derivative : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (ambient : ℝ × ℝ → ℝ) (tangential : ℝ → ℝ)
    (residual : ℝ → ℝ → G) (tangentSet : Set ℝ)
    (geometry : GaussianTubeGeometry) (i : ℕ) (epsilon : ℝ)
    (htangentSet : MeasurableSet tangentSet)
    (hderivative : ∀ z ∈ (tangentSet ×ˢ Icc (-geometry.normalRadius i)
      (geometry.normalRadius i)), HasFDerivWithinAt chart (derivative z)
        (tangentSet ×ˢ Icc (-geometry.normalRadius i) (geometry.normalRadius i)) z)
    (hinjective : Set.InjOn chart (tangentSet ×ˢ Icc (-geometry.normalRadius i)
      (geometry.normalRadius i)))
    (htangential : Integrable tangential volume)
    (htangential_nonneg : ∀ s, 0 ≤ tangential s)
    (hepsilon : 0 < epsilon)
    (hcoordinate_integrable : IntegrableOn (fun z : ℝ × ℝ =>
      |(derivative z).det| * ambient (chart z))
      (tangentSet ×ˢ Icc (-geometry.normalRadius i) (geometry.normalRadius i)) volume)
    (hcoordinate_bound : ∀ s ∈ tangentSet, ∀ h ∈ Icc (-geometry.normalRadius i)
      (geometry.normalRadius i),
      |(derivative (s, h)).det| * ambient (chart (s, h)) ≤
        tangential s * Real.exp (-(‖residual s h‖ ^ 2) / (2 * epsilon ^ 2)))
    (hnormal_lower : ∀ s ∈ tangentSet, ∀ h, |h| ≤ geometry.normalRadius i →
      (geometry.normalJacobianLower i / 2) * |h| ≤ ‖residual s h‖)
    (htangential_mass : ∫ s : ℝ, tangential s ∂volume ≤
      geometry.overlapMultiplicity i * geometry.weightedTangentialSize i /
        geometry.normalRadius i) :
    ∫ x in chart '' (tangentSet ×ˢ Icc (-geometry.normalRadius i)
      (geometry.normalRadius i)), ambient x ∂volume ≤
      (2 * Real.sqrt (2 * Real.pi) * epsilon) * gaussianTubeBudget geometry i := by
  have hlocal := integralOn_chartImage_le_of_actual_normalLower_on_tangentSet
    chart derivative ambient tangential residual tangentSet
    (geometry.normalJacobianLower i) epsilon (geometry.normalRadius i)
    htangentSet hderivative hinjective htangential htangential_nonneg
    (geometry.normalJacobianLower_pos i) hepsilon hcoordinate_integrable
    hcoordinate_bound hnormal_lower
  have hfactor_nonneg : 0 ≤
      (2 * Real.sqrt (2 * Real.pi) * epsilon) / geometry.normalJacobianLower i := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hepsilon.le
    · exact (geometry.normalJacobianLower_pos i).le
  calc
    ∫ x in chart '' (tangentSet ×ˢ Icc (-geometry.normalRadius i)
        (geometry.normalRadius i)), ambient x ∂volume ≤
        (∫ s : ℝ, tangential s ∂volume) *
          ((2 * Real.sqrt (2 * Real.pi) * epsilon) /
            geometry.normalJacobianLower i) := hlocal
    _ ≤ (geometry.overlapMultiplicity i * geometry.weightedTangentialSize i /
        geometry.normalRadius i) *
          ((2 * Real.sqrt (2 * Real.pi) * epsilon) /
            geometry.normalJacobianLower i) :=
      mul_le_mul_of_nonneg_right htangential_mass hfactor_nonneg
    _ = (2 * Real.sqrt (2 * Real.pi) * epsilon) * gaussianTubeBudget geometry i := by
      unfold gaussianTubeBudget
      field_simp [ne_of_gt (geometry.normalRadius_pos i),
        ne_of_gt (geometry.normalJacobianLower_pos i)]

end

end VPSP.P1TwoVariableTubeNormalEnvelope

#print axioms
  VPSP.P1TwoVariableTubeNormalEnvelope.integralOn_chartImage_le_of_actual_normalLower
#print axioms
  VPSP.P1TwoVariableTubeNormalEnvelope.integralOn_chartImage_le_gaussianTubeBudget
#print axioms
  VPSP.P1TwoVariableTubeNormalEnvelope.integralOn_chartImage_le_of_actual_normalLower_on_tangentSet
#print axioms
  VPSP.P1TwoVariableTubeNormalEnvelope.integralOn_chartImage_le_gaussianTubeBudget_on_tangentSet
