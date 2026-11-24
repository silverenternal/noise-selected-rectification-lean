import Research.NoiseSelectedRectification.P1GaussianNormalProfile
import Research.NoiseSelectedRectification.P1QuadraticNormalEnvelope

/-!
# Exact one-dimensional normal mass from an actual residual

This module closes the normal-direction analytic step used by P1. A real
nonlinear residual lower bound on a fixed window gives an exact Gaussian
`O(epsilon / a)` mass bound; a second theorem derives that lower bound from a
linear normal scale and a quadratic remainder. No chart Jacobian, countable
summability, or posterior-law conclusion is assumed here.
-/

namespace VPSP.P1OneDimensionalNormalMass

open MeasureTheory Set
open VPSP.P1GaussianNormalProfile
open VPSP.P1QuadraticNormalEnvelope

noncomputable section

variable {G : Type*} [NormedAddCommGroup G]

/-- Pointwise form of the true-residual normal estimate.  It is deliberately
separate from integration so a tube chart can retain its own Jacobian and
tangential factor before applying Fubini. -/
theorem gaussianLikelihood_le_of_normalLower
    (f : ℝ → G) (a epsilon h : ℝ)
    (ha : 0 < a) (hepsilon : 0 < epsilon)
    (hnormalLower : (a / 2) * |h| ≤ ‖f h‖) :
    Real.exp (-(‖f h‖ ^ 2) / (2 * epsilon ^ 2)) ≤
      Real.exp (-(((a / 2) * |h|) ^ 2) / (2 * epsilon ^ 2)) := by
  apply Real.exp_le_exp.mpr
  have hbase : 0 ≤ (a / 2) * |h| := by positivity
  have hsq : ((a / 2) * |h|) ^ 2 ≤ ‖f h‖ ^ 2 :=
    (sq_le_sq₀ hbase (norm_nonneg _)).mpr hnormalLower
  have hden : 0 < 2 * epsilon ^ 2 := by positivity
  have hdiv : ((a / 2) * |h|) ^ 2 / (2 * epsilon ^ 2) ≤
      ‖f h‖ ^ 2 / (2 * epsilon ^ 2) :=
    div_le_div_of_nonneg_right hsq hden.le
  simpa only [neg_div] using neg_le_neg hdiv

/-- A true residual with half-linear normal lower scale has the exact normal
Gaussian mass budget. The residual itself, not its linearization, appears in
the integral. -/
theorem gaussianWindowMass_of_normalLower
    (f : ℝ → G) (a epsilon rho : ℝ)
    (ha : 0 < a) (hepsilon : 0 < epsilon)
    (hcontinuous : Continuous fun h =>
      Real.exp (-(‖f h‖ ^ 2) / (2 * epsilon ^ 2)))
    (hnormalLower : ∀ h, |h| ≤ rho → (a / 2) * |h| ≤ ‖f h‖) :
    ∫ h in Icc (-rho) rho,
      Real.exp (-(‖f h‖ ^ 2) / (2 * epsilon ^ 2)) ∂volume ≤
        (2 * Real.sqrt (2 * Real.pi) * epsilon) / a := by
  let b : ℝ := (a / 2) ^ 2 / (2 * epsilon ^ 2)
  have hb : 0 < b := by
    dsimp [b]
    positivity
  calc
    ∫ h in Icc (-rho) rho,
        Real.exp (-(‖f h‖ ^ 2) / (2 * epsilon ^ 2)) ∂volume ≤
        Real.sqrt (Real.pi / b) := by
      apply setIntegral_le_gaussianMass hb (Icc (-rho) rho) measurableSet_Icc _
        hcontinuous.integrableOn_Icc
      intro h hh
      have habs : |h| ≤ rho := abs_le.mpr hh
      have hlower := hnormalLower h habs
      have hpointwise := gaussianLikelihood_le_of_normalLower f a epsilon h ha hepsilon hlower
      calc
        Real.exp (-(‖f h‖ ^ 2) / (2 * epsilon ^ 2)) ≤
            Real.exp (-((a / 2) * |h|) ^ 2 / (2 * epsilon ^ 2)) := hpointwise
        _ = Real.exp (-b * h ^ 2) := by
          congr 1
          dsimp [b]
          rw [mul_pow, sq_abs]
          ring
    _ = (2 * Real.sqrt (2 * Real.pi) * epsilon) / a := by
      dsimp [b]
      exact gaussianMass_halfLinearScale ha hepsilon

/-- A positive-refresh perturbation can be retained as an explicit offset in
the normal residual estimate.  If the true residual loses at most `delta`
against the half-linear scale, its Gaussian mass is bounded by a compact
shift window of width `O(delta / a)` plus the usual `O(epsilon / a)` normal
mass.  This is the correct analytic atom for an `O(epsilon^2)` contracted-map
perturbation; it does not discard the perturbation or silently invoke the
zero-refresh residual. -/
theorem gaussianWindowMass_of_offsetNormalLower
    (f : ℝ → G) (a epsilon rho delta : ℝ)
    (ha : 0 < a) (hepsilon : 0 < epsilon) (hdelta : 0 ≤ delta)
    (hcontinuous : Continuous fun h =>
      Real.exp (-(‖f h‖ ^ 2) / (2 * epsilon ^ 2)))
    (hnormalLower : ∀ h, |h| ≤ rho →
      (a / 2) * |h| ≤ ‖f h‖ + delta) :
    ∫ h in Icc (-rho) rho,
      Real.exp (-(‖f h‖ ^ 2) / (2 * epsilon ^ 2)) ∂volume ≤
        (8 * delta) / a +
          (4 * Real.sqrt (2 * Real.pi) * epsilon) / a := by
  let window : Set ℝ := Icc (-rho) rho
  let shift : ℝ := 4 * delta / a
  let b : ℝ := (a / 4) ^ 2 / (2 * epsilon ^ 2)
  let compactPart : ℝ → ℝ :=
    (Icc (-shift) shift).indicator (fun _ : ℝ => 1)
  let gaussianPart : ℝ → ℝ := fun h => Real.exp (-b * h ^ 2)
  have hshift : 0 ≤ shift := by
    dsimp [shift]
    positivity
  have hb : 0 < b := by
    dsimp [b]
    positivity
  have hcompact_integrable : Integrable compactPart volume := by
    dsimp [compactPart]
    exact (integrableOn_const (s := Icc (-shift) shift)
      measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hgaussian_integrable : Integrable gaussianPart volume := by
    dsimp [gaussianPart]
    exact integrable_exp_neg_mul_sq hb
  have hmajorant_integrable : Integrable (fun h => compactPart h + gaussianPart h) volume :=
    hcompact_integrable.add hgaussian_integrable
  have hpointwise : ∀ h ∈ window,
      Real.exp (-(‖f h‖ ^ 2) / (2 * epsilon ^ 2)) ≤
        compactPart h + gaussianPart h := by
    intro h hh
    change h ∈ Icc (-rho) rho at hh
    have habs : |h| ≤ rho := abs_le.mpr hh
    have hlikelihood_nonneg : 0 ≤
        Real.exp (-(‖f h‖ ^ 2) / (2 * epsilon ^ 2)) := Real.exp_nonneg _
    by_cases hsmall : h ∈ Icc (-shift) shift
    · have hlikelihood_le_one :
          Real.exp (-(‖f h‖ ^ 2) / (2 * epsilon ^ 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
      dsimp [compactPart]
      rw [Set.indicator_of_mem hsmall]
      nlinarith [Real.exp_nonneg (-b * h ^ 2)]
    · have hlarge : shift < |h| := by
        have habs_not : ¬ |h| ≤ shift := by
          intro hle
          apply hsmall
          exact abs_le.mp hle
        exact lt_of_not_ge habs_not
      have hdelta_le : delta ≤ (a / 4) * |h| := by
        have hscaled : 4 * delta < a * |h| := by
          simpa [mul_comm] using
            (div_lt_iff₀ ha).mp (by simpa [shift, mul_comm] using hlarge)
        nlinarith
      have hnormal : (a / 4) * |h| ≤ ‖f h‖ := by
        have hraw := hnormalLower h habs
        nlinarith
      have hhalf : 0 < a / 2 := by positivity
      have hgaussian_bound := gaussianLikelihood_le_of_normalLower f (a / 2)
        epsilon h hhalf hepsilon (by
          calc
            (a / 2) / 2 * |h| = (a / 4) * |h| := by ring
            _ ≤ ‖f h‖ := hnormal)
      have hprofile :
          Real.exp (-((((a / 2) / 2) * |h|) ^ 2) / (2 * epsilon ^ 2)) =
            gaussianPart h := by
        dsimp [gaussianPart, b]
        congr 1
        rw [mul_pow, sq_abs]
        ring
      dsimp [compactPart]
      rw [Set.indicator_of_notMem hsmall]
      rw [hprofile] at hgaussian_bound
      linarith
  have hset_mono :
      ∫ h in window,
        Real.exp (-(‖f h‖ ^ 2) / (2 * epsilon ^ 2)) ∂volume ≤
        ∫ h in window, compactPart h + gaussianPart h ∂volume := by
    apply setIntegral_mono_on hcontinuous.integrableOn_Icc
      hmajorant_integrable.integrableOn
      measurableSet_Icc hpointwise
  have hset_full :
      (∫ h in window, compactPart h + gaussianPart h ∂volume) ≤
        ∫ h : ℝ, compactPart h + gaussianPart h ∂volume := by
    apply setIntegral_le_integral hmajorant_integrable
    exact ae_of_all volume fun h =>
      add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) h) (Real.exp_nonneg _)
  have hcompact_mass : (∫ h : ℝ, compactPart h ∂volume) = 2 * shift := by
    dsimp [compactPart]
    rw [MeasureTheory.integral_indicator measurableSet_Icc]
    rw [MeasureTheory.integral_const]
    have hvolume : (volume.restrict (Icc (-shift) shift)).real Set.univ = 2 * shift := by
      rw [Measure.real, Measure.restrict_apply_univ (Icc (-shift) shift), Real.volume_Icc]
      rw [show shift - -shift = 2 * shift by ring,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * shift)]
    rw [hvolume]
    simp [smul_eq_mul]
  have hgaussian_mass :
      (∫ h : ℝ, gaussianPart h ∂volume) =
        (4 * Real.sqrt (2 * Real.pi) * epsilon) / a := by
    dsimp [gaussianPart]
    rw [integral_gaussian b]
    dsimp [b]
    have hscale := gaussianMass_halfLinearScale (show 0 < a / 2 by positivity) hepsilon
    rw [show (a / 2 / 2 : ℝ) = a / 4 by ring] at hscale
    calc
      Real.sqrt (Real.pi / ((a / 4) ^ 2 / (2 * epsilon ^ 2))) =
          (2 * Real.sqrt (2 * Real.pi) * epsilon) / (a / 2) := hscale
      _ = (4 * Real.sqrt (2 * Real.pi) * epsilon) / a := by
        field_simp [ne_of_gt ha]
        ring
  calc
    ∫ h in Icc (-rho) rho,
        Real.exp (-(‖f h‖ ^ 2) / (2 * epsilon ^ 2)) ∂volume ≤
        ∫ h in window, compactPart h + gaussianPart h ∂volume := by
      simpa [window] using hset_mono
    _ ≤ ∫ h : ℝ, compactPart h + gaussianPart h ∂volume := hset_full
    _ = (∫ h : ℝ, compactPart h ∂volume) +
        ∫ h : ℝ, gaussianPart h ∂volume := by
      rw [integral_add hcompact_integrable hgaussian_integrable]
    _ = (8 * delta) / a +
        (4 * Real.sqrt (2 * Real.pi) * epsilon) / a := by
      rw [hcompact_mass, hgaussian_mass]
      dsimp [shift]
      ring

/-- A linear normal scale plus a quadratic remainder supplies the actual
residual lower bound required by `gaussianWindowMass_of_normalLower`. -/
theorem gaussianWindowMass_of_quadraticNormalForm
    (f ell : ℝ → G) (a L epsilon rho : ℝ)
    (ha : 0 < a) (hL : 0 ≤ L) (hepsilon : 0 < epsilon)
    (hcontinuous : Continuous fun h =>
      Real.exp (-(‖f h‖ ^ 2) / (2 * epsilon ^ 2)))
    (hlinear : ∀ h, a * ‖h‖ ≤ ‖ell h‖)
    (hremainder : ∀ h, ‖f h - ell h‖ ≤ L * ‖h‖ ^ 2)
    (hradius : rho ≤ a / (2 * (L + 1))) :
    ∫ h in Icc (-rho) rho,
      Real.exp (-(‖f h‖ ^ 2) / (2 * epsilon ^ 2)) ∂volume ≤
        (2 * Real.sqrt (2 * Real.pi) * epsilon) / a := by
  apply gaussianWindowMass_of_normalLower f a epsilon rho ha hepsilon hcontinuous
  intro h hh
  apply norm_lower_of_linear_scale_and_quadratic_remainder f ell a L h
    ha hL (hlinear h) (hremainder h)
  have habs : |h| ≤ rho := hh
  calc
    ‖h‖ = |h| := Real.norm_eq_abs _
    _ ≤ rho := habs
    _ ≤ a / (2 * (L + 1)) := hradius

end

end VPSP.P1OneDimensionalNormalMass

#print axioms VPSP.P1OneDimensionalNormalMass.gaussianLikelihood_le_of_normalLower
#print axioms VPSP.P1OneDimensionalNormalMass.gaussianWindowMass_of_normalLower
#print axioms VPSP.P1OneDimensionalNormalMass.gaussianWindowMass_of_offsetNormalLower
#print axioms VPSP.P1OneDimensionalNormalMass.gaussianWindowMass_of_quadraticNormalForm
