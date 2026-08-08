import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionPhysicalAllocation
import Research.NoiseSelectedRectification.P1TwoNormalGaussianMass
import Research.NoiseSelectedRectification.P1TwoVariableTubeJacobian

/-!
# Gaussian evidence and literal cemetery tail for the periodic mixed witness

This module is deliberately restricted to the analytic statements supplied by
the physical allocation already proved for the actual periodic map.  It gives
one sheet-based evidence floor and converts the allocation cemetery's real
energy gap into unnormalised, rescaled, and normalized Gaussian posterior
tails.  It does not yet sum the countable isolated-tube contributions, so it
does not claim codimension-one posterior selection or a posterior-law limit.
-/

namespace VPSP.P1PeriodicMixedCodimensionGaussianTail

open Filter Topology Set MeasureTheory
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1TwoNormalGaussianMass
open VPSP.P1TwoVariableTubeJacobian

noncomputable section

/-- The actual unnormalized standard Gaussian prior, reused in the periodic
witness rather than replaced by an infinite-volume sheet calculation. -/
def periodicGaussianPrior (x : ℝ × ℝ) : ℝ :=
  Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / 2)

/-- The likelihood belongs to the real periodic residual energy. -/
def periodicAmbientLikelihood (epsilon : ℝ) (x : ℝ × ℝ) : ℝ :=
  Real.exp (-(periodicMixedEnergy x) / (2 * epsilon ^ 2))

/-- The finite-noise density which will be normalized by the same evidence
used in every subsequent cemetery estimate. -/
def periodicPosteriorDensity (epsilon : ℝ) (x : ℝ × ℝ) : ℝ :=
  periodicGaussianPrior x * periodicAmbientLikelihood epsilon x

theorem periodicMixedEnergy_nonneg (x : ℝ × ℝ) : 0 ≤ periodicMixedEnergy x := by
  unfold periodicMixedEnergy
  positivity

theorem periodicGaussianPrior_nonneg (x : ℝ × ℝ) : 0 ≤ periodicGaussianPrior x :=
  Real.exp_nonneg _

theorem periodicGaussianPrior_pos (x : ℝ × ℝ) : 0 < periodicGaussianPrior x :=
  Real.exp_pos _

theorem periodicAmbientLikelihood_nonneg (epsilon : ℝ) (x : ℝ × ℝ) :
    0 ≤ periodicAmbientLikelihood epsilon x := Real.exp_nonneg _

theorem periodicAmbientLikelihood_le_one (epsilon : ℝ) (x : ℝ × ℝ) :
    periodicAmbientLikelihood epsilon x ≤ 1 := by
  unfold periodicAmbientLikelihood
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (periodicMixedEnergy_nonneg x)) (by positivity)

theorem periodicPosteriorDensity_nonneg (epsilon : ℝ) (x : ℝ × ℝ) :
    0 ≤ periodicPosteriorDensity epsilon x :=
  mul_nonneg (periodicGaussianPrior_nonneg x) (periodicAmbientLikelihood_nonneg epsilon x)

theorem periodicPosteriorDensity_pos (epsilon : ℝ) (x : ℝ × ℝ) :
    0 < periodicPosteriorDensity epsilon x :=
  mul_pos (periodicGaussianPrior_pos x) (Real.exp_pos _)

theorem periodicPosteriorDensity_le_prior (epsilon : ℝ) (x : ℝ × ℝ) :
    periodicPosteriorDensity epsilon x ≤ periodicGaussianPrior x := by
  unfold periodicPosteriorDensity
  exact mul_le_of_le_one_right (periodicGaussianPrior_nonneg x)
    (periodicAmbientLikelihood_le_one epsilon x)

theorem continuous_periodicPosteriorDensity (epsilon : ℝ) :
    Continuous (periodicPosteriorDensity epsilon) := by
  unfold periodicPosteriorDensity periodicGaussianPrior periodicAmbientLikelihood
    periodicMixedEnergy periodicMixedForward
  fun_prop

theorem integrable_periodicGaussianPrior : Integrable periodicGaussianPrior volume := by
  have hfactor : Integrable (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hproduct : Integrable (fun x : ℝ × ℝ =>
      Real.exp (-(1 / 2 : ℝ) * x.1 ^ 2) *
        Real.exp (-(1 / 2 : ℝ) * x.2 ^ 2)) volume := by
    rw [Measure.volume_eq_prod]
    exact hfactor.mul_prod hfactor
  refine hproduct.congr ?_
  filter_upwards with x
  unfold periodicGaussianPrior
  rw [← Real.exp_add]
  congr 1
  ring

theorem integrable_periodicPosteriorDensity (epsilon : ℝ) :
    Integrable (periodicPosteriorDensity epsilon) volume := by
  refine integrable_periodicGaussianPrior.mono'
    (continuous_periodicPosteriorDensity epsilon).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (periodicPosteriorDensity_nonneg epsilon x)]
  exact periodicPosteriorDensity_le_prior epsilon x

/-- The genuine normalizing evidence, defined only after integrability is
proved for the same finite-noise density. -/
def periodicEvidence (epsilon : ℝ) : ℝ :=
  ∫ x : ℝ × ℝ, periodicPosteriorDensity epsilon x ∂volume

theorem periodicEvidence_pos (epsilon : ℝ) : 0 < periodicEvidence epsilon := by
  unfold periodicEvidence
  exact integral_pos_of_integrable_nonneg_nonzero
    (continuous_periodicPosteriorDensity epsilon)
    (integrable_periodicPosteriorDensity epsilon)
    (fun x => periodicPosteriorDensity_nonneg epsilon x)
    (periodicPosteriorDensity_pos epsilon (0, 0)).ne'

/-- The normalized density is tied to `periodicEvidence`, not to a local
sheet proxy. -/
def periodicPosteriorWeight (epsilon : ℝ) (x : ℝ × ℝ) : ℝ :=
  periodicPosteriorDensity epsilon x / periodicEvidence epsilon

theorem periodicPosteriorWeight_nonneg (epsilon : ℝ) (x : ℝ × ℝ) :
    0 ≤ periodicPosteriorWeight epsilon x :=
  div_nonneg (periodicPosteriorDensity_nonneg epsilon x) (periodicEvidence_pos epsilon).le

theorem integrable_periodicPosteriorWeight (epsilon : ℝ) :
    Integrable (periodicPosteriorWeight epsilon) volume := by
  unfold periodicPosteriorWeight
  exact (integrable_periodicPosteriorDensity epsilon).div_const _

theorem integral_periodicPosteriorWeight_eq_one (epsilon : ℝ) :
    ∫ x : ℝ × ℝ, periodicPosteriorWeight epsilon x ∂volume = 1 := by
  unfold periodicPosteriorWeight periodicEvidence
  rw [integral_div]
  exact div_self (periodicEvidence_pos epsilon).ne'

/-- A tangentially compact, normally epsilon-scaled rectangle inside the
physical sheet tube. -/
def periodicSheetEvidenceBox (epsilon : ℝ) : Set (ℝ × ℝ) :=
  Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-epsilon) epsilon

theorem periodicPosteriorDensity_sheetEvidenceBox_lower
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon_half : epsilon ≤ 1 / 2)
    {z : ℝ × ℝ} (hz : z ∈ periodicSheetEvidenceBox epsilon) :
    Real.exp (-(15 / 8 : ℝ)) ≤ periodicPosteriorDensity epsilon z := by
  obtain ⟨hs, hh⟩ := hz
  have habss : |z.1| ≤ 1 / 2 := abs_le.mpr hs
  have habsh : |z.2| ≤ epsilon := abs_le.mpr hh
  have habsh_half : |z.2| ≤ 1 / 2 := habsh.trans hepsilon_half
  have hsquare : z.1 ^ 2 ≤ 1 / 4 := by
    have hsq := (sq_le_sq₀ (abs_nonneg z.1) (by norm_num : 0 ≤ (1 / 2 : ℝ))).mpr habss
    rw [sq_abs] at hsq
    norm_num at hsq ⊢
    exact hsq
  have hhsquare : z.2 ^ 2 ≤ epsilon ^ 2 := by
    have hsq := (sq_le_sq₀ (abs_nonneg z.2) hepsilon.le).mpr habsh
    simpa [sq_abs] using hsq
  have hprior_energy : z.1 ^ 2 + z.2 ^ 2 ≤ 1 / 2 := by
    nlinarith
  have hprior : Real.exp (-(1 / 4 : ℝ)) ≤ periodicGaussianPrior z := by
    unfold periodicGaussianPrior
    apply Real.exp_le_exp.mpr
    linarith
  have hvertical_sq : (z.2 - 1) ^ 2 ≤ 9 / 4 := by
    have hinterval : -(1 / 2 : ℝ) ≤ z.2 ∧ z.2 ≤ 1 / 2 := abs_le.mp habsh_half
    nlinarith [sq_nonneg (z.2 + 1 / 2)]
  have henergy : periodicMixedEnergy z ≤ (13 / 4 : ℝ) * epsilon ^ 2 := by
    rw [show z = (z.1, z.2) by ext <;> rfl, periodicMixedEnergy_on_sheet]
    calc
      z.2 ^ 2 * (Real.sin (Real.pi * z.1) ^ 2 + (z.2 - 1) ^ 2) ≤
          z.2 ^ 2 * (1 + 9 / 4 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg z.2)
        linarith [Real.sin_sq_le_one (Real.pi * z.1)]
      _ ≤ epsilon ^ 2 * (1 + 9 / 4 : ℝ) := by
        exact mul_le_mul_of_nonneg_right hhsquare (by norm_num)
      _ = (13 / 4 : ℝ) * epsilon ^ 2 := by ring
  have hlikelihood : Real.exp (-(13 / 8 : ℝ)) ≤ periodicAmbientLikelihood epsilon z := by
    unfold periodicAmbientLikelihood
    apply Real.exp_le_exp.mpr
    have hden : 0 < 2 * epsilon ^ 2 := by positivity
    have hdiv : periodicMixedEnergy z / (2 * epsilon ^ 2) ≤ 13 / 8 := by
      calc
        periodicMixedEnergy z / (2 * epsilon ^ 2) ≤
            ((13 / 4 : ℝ) * epsilon ^ 2) / (2 * epsilon ^ 2) :=
          div_le_div_of_nonneg_right henergy hden.le
        _ = 13 / 8 := by
          field_simp [ne_of_gt hepsilon]
          norm_num
    calc
      -(13 / 8 : ℝ) ≤ -(periodicMixedEnergy z / (2 * epsilon ^ 2)) := neg_le_neg hdiv
      _ = -(periodicMixedEnergy z) / (2 * epsilon ^ 2) := by ring
  unfold periodicPosteriorDensity
  calc
    Real.exp (-(15 / 8 : ℝ)) =
        Real.exp (-(1 / 4 : ℝ)) * Real.exp (-(13 / 8 : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ periodicGaussianPrior z * periodicAmbientLikelihood epsilon z :=
      mul_le_mul hprior hlikelihood (Real.exp_nonneg _) (periodicGaussianPrior_nonneg z)

/-- The sheet supplies an explicit codimension-one evidence floor for the
same ambient posterior: no leading-coefficient proxy is used. -/
theorem periodicEvidence_lower_linear
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon_half : epsilon ≤ 1 / 2) :
    2 * epsilon * Real.exp (-(15 / 8 : ℝ)) ≤ periodicEvidence epsilon := by
  let box : Set (ℝ × ℝ) := periodicSheetEvidenceBox epsilon
  let lower : ℝ := Real.exp (-(15 / 8 : ℝ))
  have hbox : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
  have hcompact : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hconstant_integrable : IntegrableOn (fun _ : ℝ × ℝ => lower) box volume :=
    continuous_const.continuousOn.integrableOn_compact hcompact
  have hdensity_integrable : IntegrableOn (periodicPosteriorDensity epsilon) box volume :=
    (integrable_periodicPosteriorDensity epsilon).integrableOn
  have hbox_lower :
      (∫ z in box, lower ∂volume) ≤
        ∫ z in box, periodicPosteriorDensity epsilon z ∂volume := by
    apply setIntegral_mono_on hconstant_integrable hdensity_integrable hbox
    intro z hz
    simpa [box, lower] using
      (periodicPosteriorDensity_sheetEvidenceBox_lower hepsilon hepsilon_half hz)
  have hbox_full :
      (∫ z in box, periodicPosteriorDensity epsilon z ∂volume) ≤ periodicEvidence epsilon := by
    unfold periodicEvidence
    apply setIntegral_le_integral (integrable_periodicPosteriorDensity epsilon)
    exact ae_of_all volume fun z => periodicPosteriorDensity_nonneg epsilon z
  have hbox_volume : (volume.restrict box).real Set.univ = 2 * epsilon := by
    rw [Measure.real, Measure.restrict_apply_univ box]
    dsimp [box, periodicSheetEvidenceBox]
    rw [Measure.volume_eq_prod]
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    norm_num
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ epsilon + epsilon)]
    ring
  have hconstant_mass : (∫ z in box, lower ∂volume) = 2 * epsilon * lower := by
    rw [MeasureTheory.integral_const, hbox_volume]
    simp [smul_eq_mul]
  calc
    2 * epsilon * Real.exp (-(15 / 8 : ℝ)) = ∫ z in box, lower ∂volume := by
      symm
      simpa [lower] using hconstant_mass
    _ ≤ ∫ z in box, periodicPosteriorDensity epsilon z ∂volume := hbox_lower
    _ ≤ periodicEvidence epsilon := hbox_full

/-- The cemetery's literal residual gap gives a pointwise Gaussian
likelihood tail. -/
theorem periodicAmbientLikelihood_le_cemetery_tail
    {epsilon : ℝ} (hepsilon : 0 < epsilon) {x : ℝ × ℝ}
    (hx : x ∈ periodicTubeCemetery epsilon) :
    periodicAmbientLikelihood epsilon x ≤ Real.exp (-(1 / 32 : ℝ) / epsilon ^ 2) := by
  unfold periodicAmbientLikelihood
  apply Real.exp_le_exp.mpr
  have henergy : (1 / 16 : ℝ) ≤ periodicMixedEnergy x :=
    one_sixteenth_le_periodicEnergy_on_periodicTubeCemetery hx
  have hden : 0 < 2 * epsilon ^ 2 := by positivity
  have hquotient : (1 / 16 : ℝ) / (2 * epsilon ^ 2) ≤
      periodicMixedEnergy x / (2 * epsilon ^ 2) :=
    div_le_div_of_nonneg_right henergy hden.le
  calc
    -(periodicMixedEnergy x) / (2 * epsilon ^ 2) =
        -(periodicMixedEnergy x / (2 * epsilon ^ 2)) := by ring
    _ ≤ -((1 / 16 : ℝ) / (2 * epsilon ^ 2)) := neg_le_neg hquotient
    _ = -(1 / 32 : ℝ) / epsilon ^ 2 := by ring

/-- Actual unnormalized cemetery mass bound.  The finite coefficient is the
integral of the real Gaussian prior, not an assumed envelope. -/
theorem periodicPosteriorDensity_cemetery_mass_le
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∫ x in periodicTubeCemetery epsilon, periodicPosteriorDensity epsilon x ∂volume ≤
      Real.exp (-(1 / 32 : ℝ) / epsilon ^ 2) *
        ∫ x : ℝ × ℝ, periodicGaussianPrior x ∂volume := by
  let tail : ℝ := Real.exp (-(1 / 32 : ℝ) / epsilon ^ 2)
  have hdensity : IntegrableOn (periodicPosteriorDensity epsilon)
      (periodicTubeCemetery epsilon) volume :=
    (integrable_periodicPosteriorDensity epsilon).integrableOn
  have hmajorant : IntegrableOn (fun x : ℝ × ℝ => tail * periodicGaussianPrior x)
      (periodicTubeCemetery epsilon) volume :=
    (integrable_periodicGaussianPrior.const_mul tail).integrableOn
  have hcemetery : MeasurableSet (periodicTubeCemetery epsilon) := by
    unfold periodicTubeCemetery
    exact (MeasurableSet.iUnion fun i => measurableSet_periodicTubeCell 0 i).compl
  have hpointwise : ∀ x ∈ periodicTubeCemetery epsilon,
      periodicPosteriorDensity epsilon x ≤ tail * periodicGaussianPrior x := by
    intro x hx
    unfold periodicPosteriorDensity
    calc
      periodicGaussianPrior x * periodicAmbientLikelihood epsilon x ≤
          periodicGaussianPrior x * tail := by
        apply mul_le_mul_of_nonneg_left
          (periodicAmbientLikelihood_le_cemetery_tail hepsilon hx)
          (periodicGaussianPrior_nonneg x)
      _ = tail * periodicGaussianPrior x := by ring
  calc
    ∫ x in periodicTubeCemetery epsilon, periodicPosteriorDensity epsilon x ∂volume ≤
        ∫ x in periodicTubeCemetery epsilon, tail * periodicGaussianPrior x ∂volume :=
      setIntegral_mono_on hdensity hmajorant hcemetery hpointwise
    _ = tail * (∫ x in periodicTubeCemetery epsilon, periodicGaussianPrior x ∂volume) := by
      rw [integral_const_mul]
    _ ≤ tail * (∫ x : ℝ × ℝ, periodicGaussianPrior x ∂volume) := by
      apply mul_le_mul_of_nonneg_left
      · apply setIntegral_le_integral integrable_periodicGaussianPrior
        exact ae_of_all volume fun x => periodicGaussianPrior_nonneg x
      · exact Real.exp_nonneg _
    _ = Real.exp (-(1 / 32 : ℝ) / epsilon ^ 2) *
          ∫ x : ℝ × ℝ, periodicGaussianPrior x ∂volume := by rfl

/-- The cemetery remains negligible even after the codimension-one evidence
rescaling. -/
theorem rescaled_periodicCemeteryDensity_mass_tendsto_zero :
    Tendsto (fun epsilon : ℝ =>
      epsilon⁻¹ * ∫ x in periodicTubeCemetery epsilon,
        periodicPosteriorDensity epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ epsilon⁻¹ * ∫ x in periodicTubeCemetery epsilon,
        periodicPosteriorDensity epsilon x ∂volume := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact mul_nonneg (inv_nonneg.mpr hepsilon.le)
      (integral_nonneg fun x => periodicPosteriorDensity_nonneg epsilon x)
  have hupper : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      epsilon⁻¹ * ∫ x in periodicTubeCemetery epsilon,
        periodicPosteriorDensity epsilon x ∂volume ≤
      (∫ x : ℝ × ℝ, periodicGaussianPrior x ∂volume) *
        (epsilon⁻¹ * Real.exp (-(1 / 32 : ℝ) * epsilon⁻¹ ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hmass := periodicPosteriorDensity_cemetery_mass_le hepsilon
    have htail_eq : Real.exp (-(1 / 32 : ℝ) / epsilon ^ 2) =
        Real.exp (-(1 / 32 : ℝ) * epsilon⁻¹ ^ 2) := by
      congr 1
      have hepsilon_pos : 0 < epsilon := hepsilon
      field_simp [ne_of_gt hepsilon_pos]
    have hprior_nonneg : 0 ≤ ∫ x : ℝ × ℝ, periodicGaussianPrior x ∂volume :=
      integral_nonneg fun x => periodicGaussianPrior_nonneg x
    calc
      epsilon⁻¹ * ∫ x in periodicTubeCemetery epsilon,
          periodicPosteriorDensity epsilon x ∂volume ≤
          epsilon⁻¹ *
            (Real.exp (-(1 / 32 : ℝ) / epsilon ^ 2) *
              ∫ x : ℝ × ℝ, periodicGaussianPrior x ∂volume) :=
        mul_le_mul_of_nonneg_left hmass (inv_nonneg.mpr hepsilon.le)
      _ = (∫ x : ℝ × ℝ, periodicGaussianPrior x ∂volume) *
          (epsilon⁻¹ * Real.exp (-(1 / 32 : ℝ) * epsilon⁻¹ ^ 2)) := by
        rw [htail_eq]
        ring
  have hreference : Tendsto
      (fun r : ℝ => Real.exp (-(1 / 2 : ℝ) * r)) atTop (𝓝 0) := by
    exact Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-(1 / 2 : ℝ) < 0)))
  have hpoly : Tendsto
      (fun r : ℝ => r ^ (1 : ℕ) * Real.exp (-(1 / 32 : ℝ) * r ^ 2))
      atTop (𝓝 0) := by
    have hrpow : Tendsto
        (fun r : ℝ => r ^ (1 : ℝ) * Real.exp (-(1 / 32 : ℝ) * r ^ 2))
        atTop (𝓝 0) :=
      (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg
        (s := (1 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 32)).tendsto_zero_of_tendsto hreference
    simpa using hrpow
  have htail := hpoly.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hlim : Tendsto (fun epsilon : ℝ =>
      (∫ x : ℝ × ℝ, periodicGaussianPrior x ∂volume) *
        (epsilon⁻¹ * Real.exp (-(1 / 32 : ℝ) * epsilon⁻¹ ^ 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Function.comp_def] using htail.const_mul
      (∫ x : ℝ × ℝ, periodicGaussianPrior x ∂volume)
  exact squeeze_zero' hnonneg hupper hlim

/-- The true normalized posterior of the literal cemetery is also negligible.
This is obtained by dividing the same finite-noise cemetery integral by the
sheet evidence floor, not by a separately supplied complement mass. -/
theorem periodicPosteriorWeight_cemetery_mass_tendsto_zero :
    Tendsto (fun epsilon : ℝ =>
      ∫ x in periodicTubeCemetery epsilon, periodicPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ ∫ x in periodicTubeCemetery epsilon, periodicPosteriorWeight epsilon x ∂volume := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact integral_nonneg fun x => periodicPosteriorWeight_nonneg epsilon x
  have hupper : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x in periodicTubeCemetery epsilon, periodicPosteriorWeight epsilon x ∂volume) ≤
      ((∫ x : ℝ × ℝ, periodicGaussianPrior x ∂volume) /
        (2 * Real.exp (-(15 / 8 : ℝ)))) *
        (epsilon⁻¹ * Real.exp (-(1 / 32 : ℝ) * epsilon⁻¹ ^ 2)) := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
      with epsilon hepsilon
    have hepsilon_pos : 0 < epsilon := hepsilon.1
    have hmass := periodicPosteriorDensity_cemetery_mass_le hepsilon_pos
    have hevidence := periodicEvidence_lower_linear hepsilon_pos hepsilon.2
    have hpos : 0 < periodicEvidence epsilon := periodicEvidence_pos epsilon
    have hlower_pos : 0 < 2 * epsilon * Real.exp (-(15 / 8 : ℝ)) := by positivity
    have hprior_nonneg : 0 ≤ ∫ x : ℝ × ℝ, periodicGaussianPrior x ∂volume :=
      integral_nonneg fun x => periodicGaussianPrior_nonneg x
    have htail_nonneg : 0 ≤ Real.exp (-(1 / 32 : ℝ) / epsilon ^ 2) := Real.exp_nonneg _
    have htail_eq : Real.exp (-(1 / 32 : ℝ) / epsilon ^ 2) =
        Real.exp (-(1 / 32 : ℝ) * epsilon⁻¹ ^ 2) := by
      congr 1
      field_simp [ne_of_gt hepsilon_pos]
    calc
      (∫ x in periodicTubeCemetery epsilon, periodicPosteriorWeight epsilon x ∂volume) =
          (∫ x in periodicTubeCemetery epsilon, periodicPosteriorDensity epsilon x ∂volume) /
            periodicEvidence epsilon := by
        unfold periodicPosteriorWeight
        rw [integral_div]
      _ ≤ (Real.exp (-(1 / 32 : ℝ) / epsilon ^ 2) *
          ∫ x : ℝ × ℝ, periodicGaussianPrior x ∂volume) / periodicEvidence epsilon :=
        div_le_div_of_nonneg_right hmass hpos.le
      _ ≤ (Real.exp (-(1 / 32 : ℝ) / epsilon ^ 2) *
          ∫ x : ℝ × ℝ, periodicGaussianPrior x ∂volume) /
          (2 * epsilon * Real.exp (-(15 / 8 : ℝ))) :=
        div_le_div_of_nonneg_left (mul_nonneg htail_nonneg hprior_nonneg) hlower_pos hevidence
      _ = ((∫ x : ℝ × ℝ, periodicGaussianPrior x ∂volume) /
          (2 * Real.exp (-(15 / 8 : ℝ)))) *
          (epsilon⁻¹ * Real.exp (-(1 / 32 : ℝ) * epsilon⁻¹ ^ 2)) := by
        rw [htail_eq]
        field_simp [ne_of_gt hepsilon_pos, ne_of_gt (Real.exp_pos (-(15 / 8 : ℝ)))]
  have hreference : Tendsto
      (fun r : ℝ => Real.exp (-(1 / 2 : ℝ) * r)) atTop (𝓝 0) := by
    exact Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-(1 / 2 : ℝ) < 0)))
  have hpoly : Tendsto
      (fun r : ℝ => r ^ (1 : ℕ) * Real.exp (-(1 / 32 : ℝ) * r ^ 2))
      atTop (𝓝 0) := by
    have hrpow : Tendsto
        (fun r : ℝ => r ^ (1 : ℝ) * Real.exp (-(1 / 32 : ℝ) * r ^ 2))
        atTop (𝓝 0) :=
      (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg
        (s := (1 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 32)).tendsto_zero_of_tendsto hreference
    simpa using hrpow
  have htail := hpoly.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hlim : Tendsto (fun epsilon : ℝ =>
      ((∫ x : ℝ × ℝ, periodicGaussianPrior x ∂volume) /
        (2 * Real.exp (-(15 / 8 : ℝ)))) *
        (epsilon⁻¹ * Real.exp (-(1 / 32 : ℝ) * epsilon⁻¹ ^ 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Function.comp_def] using htail.const_mul
      ((∫ x : ℝ × ℝ, periodicGaussianPrior x ∂volume) /
        (2 * Real.exp (-(15 / 8 : ℝ))))
  exact squeeze_zero' hnonneg hupper hlim

/-- The concrete `Int` enumeration used by the physical allocation has an
explicit proper depth.  This is not an assumed `Summable` envelope: it is a
calculation from the allocation's own `Equiv.intEquivNat` indexing. -/
theorem periodicIsolatedIndex_depth_le (i : ℕ) :
    i ≤ 2 * (periodicIsolatedIndex i).natAbs + 2 := by
  rw [← Equiv.apply_symm_apply Equiv.intEquivNat i]
  simp only [periodicIsolatedIndex, Equiv.symm_apply_apply]
  cases hindex : Equiv.intEquivNat.symm i with
  | ofNat n =>
      rw [show Equiv.intEquivNat (Int.ofNat n) = 2 * n by rfl]
      change 2 * n ≤ 2 * n + 2
      omega
  | negSucc n =>
      rw [show Equiv.intEquivNat (Int.negSucc n) = 2 * n + 1 by rfl]
      simp only [Int.natAbs_negSucc]
      omega

/-- Squared distance of the actual isolated branch controls its natural
enumeration depth.  The small additive constant is kept explicit, rather
than hiding it inside a caller-provided exhaustion certificate. -/
theorem periodicIsolatedIndex_sq_lower (i : ℕ) :
    (i : ℝ) / 2 - 1 ≤ (periodicIsolatedIndex i : ℝ) ^ 2 := by
  have hlinear : (i : ℝ) / 2 - 1 ≤ ((periodicIsolatedIndex i).natAbs : ℝ) := by
    have hdepth := periodicIsolatedIndex_depth_le i
    have hdepth_real : (i : ℝ) ≤ 2 * ((periodicIsolatedIndex i).natAbs : ℝ) + 2 := by
      exact_mod_cast hdepth
    nlinarith
  have hnat_sq : ((periodicIsolatedIndex i).natAbs : ℝ) ≤
      ((periodicIsolatedIndex i).natAbs : ℝ) ^ 2 := by
    generalize hnat_abs : (periodicIsolatedIndex i).natAbs = m
    cases m with
    | zero => norm_num
    | succ m =>
        have hpositive : 1 ≤ (m.succ : ℝ) := by
          exact_mod_cast (Nat.succ_le_succ (Nat.zero_le m))
        nlinarith
  calc
    (i : ℝ) / 2 - 1 ≤ ((periodicIsolatedIndex i).natAbs : ℝ) := hlinear
    _ ≤ ((periodicIsolatedIndex i).natAbs : ℝ) ^ 2 := hnat_sq
    _ = (periodicIsolatedIndex i : ℝ) ^ 2 := by
      have hcast : ((Int.natAbs (periodicIsolatedIndex i) : ℕ) : ℝ) =
          abs ((periodicIsolatedIndex i : ℤ) : ℝ) := by
        calc
          ((Int.natAbs (periodicIsolatedIndex i) : ℕ) : ℝ) =
              ((Int.natAbs (periodicIsolatedIndex i) : ℤ) : ℝ) := by norm_num
          _ = ((|periodicIsolatedIndex i| : ℤ) : ℝ) :=
            congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs (periodicIsolatedIndex i))
          _ = abs ((periodicIsolatedIndex i : ℤ) : ℝ) := Int.cast_abs
      rw [hcast, sq_abs]

/-- The real Gaussian amplitude at each allocated isolated branch.  It is
defined from the branch position, so later tube estimates can cite a verified
geometric quantity rather than introduce an arbitrary sequence. -/
def periodicIsolatedGaussianBudget (i : ℕ) : ℝ :=
  Real.exp (-((periodicIsolatedIndex i : ℝ) ^ 2) / 4)

theorem periodicIsolatedGaussianBudget_nonneg (i : ℕ) :
    0 ≤ periodicIsolatedGaussianBudget i := Real.exp_nonneg _

/-- Gaussian decay along the actual enumeration. -/
theorem periodicIsolatedGaussianBudget_le_geometric (i : ℕ) :
    periodicIsolatedGaussianBudget i ≤
      Real.exp (1 / 4 : ℝ) * Real.exp (-((i : ℝ) / 8)) := by
  unfold periodicIsolatedGaussianBudget
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq := periodicIsolatedIndex_sq_lower i
  linarith

/-- Countable isolated branches have a derived, concrete Gaussian envelope.
This establishes only the index-side summability.  A later module must still
derive the corresponding *tube mass* bound from the real two-dimensional
likelihood and then reassemble the posterior. -/
theorem summable_periodicIsolatedGaussianBudget :
    Summable periodicIsolatedGaussianBudget := by
  have hgeometric : Summable (fun i : ℕ => Real.exp (-((i : ℝ) / 8))) := by
    have hbase : Summable (fun i : ℕ => Real.exp ((i : ℝ) * (-(1 / 8 : ℝ)))) :=
      Real.summable_exp_nat_mul_iff.mpr (by norm_num)
    simpa [div_eq_mul_inv] using hbase
  have hscaled : Summable (fun i : ℕ =>
      Real.exp (1 / 4 : ℝ) * Real.exp (-((i : ℝ) / 8))) := hgeometric.mul_left _
  apply hscaled.of_nonneg_of_le periodicIsolatedGaussianBudget_nonneg
  exact periodicIsolatedGaussianBudget_le_geometric

/-- The standard Gaussian prior on every actual isolated box is controlled by
the derived branch-position envelope.  The factor comes from the box's
literal horizontal radius `1/4`; it is not a hand-written chart weight. -/
theorem periodicGaussianPrior_le_isolatedBudget {i : ℕ} {z : ℝ × ℝ}
    (hz : z ∈ periodicIsolatedTube (periodicIsolatedIndex i)) :
    periodicGaussianPrior z ≤
      Real.exp (1 / 32 : ℝ) * periodicIsolatedGaussianBudget i := by
  have hxrange : (periodicIsolatedIndex i : ℝ) - 1 / 4 < z.1 ∧
      z.1 < (periodicIsolatedIndex i : ℝ) + 1 / 4 := hz.1
  have habs : |z.1 - (periodicIsolatedIndex i : ℝ)| ≤ 1 / 4 := by
    rw [abs_le]
    constructor <;> linarith
  have hdiff_sq : (z.1 - (periodicIsolatedIndex i : ℝ)) ^ 2 ≤ 1 / 16 := by
    have hsquare := (sq_le_sq₀ (abs_nonneg (z.1 - (periodicIsolatedIndex i : ℝ)))
      (by norm_num : 0 ≤ (1 / 4 : ℝ))).mpr habs
    rw [sq_abs] at hsquare
    norm_num at hsquare ⊢
    exact hsquare
  have hxsq : (periodicIsolatedIndex i : ℝ) ^ 2 ≤ 2 * z.1 ^ 2 + 1 / 8 := by
    nlinarith [sq_nonneg (z.1 + (z.1 - (periodicIsolatedIndex i : ℝ)))]
  unfold periodicGaussianPrior periodicIsolatedGaussianBudget
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hy : 0 ≤ z.2 ^ 2 := sq_nonneg _
  linarith

/-- The real finite-noise density inherits the same branch envelope because
the likelihood is at most one.  This is only a finite-mass control; it does
not replace the missing codimension-two `O(epsilon^2)` tube calculation. -/
theorem periodicPosteriorDensity_le_isolatedBudget (epsilon : ℝ) {i : ℕ} {z : ℝ × ℝ}
    (hz : z ∈ periodicIsolatedTube (periodicIsolatedIndex i)) :
    periodicPosteriorDensity epsilon z ≤
      Real.exp (1 / 32 : ℝ) * periodicIsolatedGaussianBudget i := by
  calc
    periodicPosteriorDensity epsilon z ≤ periodicGaussianPrior z :=
      periodicPosteriorDensity_le_prior epsilon z
    _ ≤ Real.exp (1 / 32 : ℝ) * periodicIsolatedGaussianBudget i :=
      periodicGaussianPrior_le_isolatedBudget hz

/-- The boxwise prior envelope is summable under the actual enumeration. -/
theorem summable_periodicIsolatedPriorEnvelope :
    Summable (fun i : ℕ => Real.exp (1 / 32 : ℝ) * periodicIsolatedGaussianBudget i) :=
  summable_periodicIsolatedGaussianBudget.mul_left _

/-- Closed normal-coordinate rectangle used only as a COV majorant for the
open physical isolated box.  Its boundary is measure-zero, but retaining the
closed rectangle makes both compact integrability and the real translation
chart explicit. -/
def periodicIsolatedCoordinateBox : Set (ℝ × ℝ) :=
  Icc (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)

def periodicIsolatedCoordinateDerivative : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![1, 0; 0, 1]).toContinuousLinearMap

theorem hasFDerivAt_periodicIsolatedTubeCoordinate (n : ℤ) (z : ℝ × ℝ) :
    HasFDerivAt (periodicIsolatedTubeCoordinate n) periodicIsolatedCoordinateDerivative z := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have hfirst : HasFDerivAt (fun w : ℝ × ℝ => (n : ℝ) + w.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    simpa using hfst.const_add (n : ℝ)
  have hsecond : HasFDerivAt (fun w : ℝ × ℝ => 1 + w.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    simpa using hsnd.const_add 1
  unfold periodicIsolatedTubeCoordinate periodicIsolatedCoordinateDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert HasFDerivAt.prodMk hfirst hsecond using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro w
  apply Prod.ext <;> simp

theorem periodicIsolatedCoordinateDerivative_det : periodicIsolatedCoordinateDerivative.det = 1 := by
  unfold periodicIsolatedCoordinateDerivative
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

theorem periodicIsolatedTubeCoordinate_bijective (n : ℤ) :
    Function.Bijective (periodicIsolatedTubeCoordinate n) := by
  constructor
  · intro a b hab
    have hfirst : (n : ℝ) + a.1 = (n : ℝ) + b.1 := by
      simpa [periodicIsolatedTubeCoordinate] using congrArg Prod.fst hab
    have hsecond : 1 + a.2 = 1 + b.2 := by
      simpa [periodicIsolatedTubeCoordinate] using congrArg Prod.snd hab
    exact Prod.ext (by linarith) (by linarith)
  · intro z
    refine ⟨(z.1 - (n : ℝ), z.2 - 1), ?_⟩
    ext <;> simp [periodicIsolatedTubeCoordinate]

/-- Exact local change of variables for each periodic isolated translation
chart.  The determinant is proved to be one for this chart, rather than
silently treating the coordinate density as ambient mass. -/
theorem integralOn_periodicIsolatedTubeImage_eq_comp
    (n : ℤ) (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) (f : ℝ × ℝ → ℝ) :
    ∫ x in periodicIsolatedTubeCoordinate n '' s, f x ∂volume =
      ∫ z in s, f (periodicIsolatedTubeCoordinate n z) ∂volume := by
  simpa only [periodicIsolatedCoordinateDerivative_det, abs_one, one_mul] using
    (VPSP.P1TwoVariableTubeJacobian.integralOn_image_eq_integralOn_abs_det_fderiv_mul
      (periodicIsolatedTubeCoordinate n) (fun _ => periodicIsolatedCoordinateDerivative) s hs
      (fun z _ => (hasFDerivAt_periodicIsolatedTubeCoordinate n z).hasFDerivWithinAt)
      (periodicIsolatedTubeCoordinate_bijective n).injective.injOn f)

/-- The open allocated isolated box is owned by the image of the closed
normal-coordinate rectangle, allowing a compact COV majorant without
changing the physical allocation. -/
theorem periodicIsolatedTube_subset_coordinateBoxImage (n : ℤ) :
    periodicIsolatedTube n ⊆ periodicIsolatedTubeCoordinate n '' periodicIsolatedCoordinateBox := by
  intro z hz
  refine ⟨(z.1 - (n : ℝ), z.2 - 1), ?_, ?_⟩
  · constructor
    · rw [mem_Icc]
      constructor <;> linarith [hz.1.1, hz.1.2]
    · rw [mem_Icc]
      constructor <;> linarith [hz.2.1, hz.2.2]
  · apply Prod.ext <;> dsimp [periodicIsolatedTubeCoordinate] <;> ring

/-- Scalar residual used only to apply the existing two-normal Gaussian
integration theorem to the actual Euclidean energy, avoiding any confusion
with Lean's product-space norm convention. -/
def periodicIsolatedCoordinateResidual (n : ℤ) (z : ℝ × ℝ) : ℝ :=
  Real.sqrt (periodicMixedEnergy (periodicIsolatedTubeCoordinate n z))

theorem periodicIsolatedCoordinateResidual_sq (n : ℤ) (z : ℝ × ℝ) :
    ‖periodicIsolatedCoordinateResidual n z‖ ^ 2 =
      periodicMixedEnergy (periodicIsolatedTubeCoordinate n z) := by
  unfold periodicIsolatedCoordinateResidual
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt]
  exact periodicMixedEnergy_nonneg _

theorem periodicIsolatedCoordinate_energy_lower (n : ℤ) {z : ℝ × ℝ}
    (hz : z ∈ periodicIsolatedCoordinateBox) :
    (2 / 2 : ℝ) ^ 2 * z.1 ^ 2 + (1 / 2 : ℝ) ^ 2 * z.2 ^ 2 ≤
      ‖periodicIsolatedCoordinateResidual n z‖ ^ 2 := by
  rw [periodicIsolatedCoordinateResidual_sq]
  calc
    (2 / 2 : ℝ) ^ 2 * z.1 ^ 2 + (1 / 2 : ℝ) ^ 2 * z.2 ^ 2 =
        z.1 ^ 2 + z.2 ^ 2 / 4 := by ring
    _ ≤ periodicMixedEnergy (periodicIsolatedTubeCoordinate n z) := by
      apply periodicIsolated_energy_lower_bound
      · exact abs_le.mpr hz.1
      · exact abs_le.mpr hz.2

theorem continuous_periodicIsolatedCoordinateLikelihood (n : ℤ) (epsilon : ℝ) :
    Continuous (fun z : ℝ × ℝ =>
      Real.exp (-(‖periodicIsolatedCoordinateResidual n z‖ ^ 2) / (2 * epsilon ^ 2))) := by
  unfold periodicIsolatedCoordinateResidual periodicMixedEnergy periodicMixedForward
    periodicIsolatedTubeCoordinate
  fun_prop

theorem integrableOn_periodicIsolatedCoordinateLikelihood (n : ℤ) (epsilon : ℝ) :
    IntegrableOn (fun z : ℝ × ℝ =>
      Real.exp (-(‖periodicIsolatedCoordinateResidual n z‖ ^ 2) / (2 * epsilon ^ 2)))
      periodicIsolatedCoordinateBox volume := by
  apply (continuous_periodicIsolatedCoordinateLikelihood n epsilon).continuousOn.integrableOn_compact
  exact isCompact_Icc.prod isCompact_Icc

/-- The actual energy of a periodic isolated branch gives the exact
codimension-two `4*pi*epsilon^2` coordinate mass scale. -/
theorem periodicIsolatedCoordinateLikelihood_mass_le (n : ℤ) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    ∫ z in periodicIsolatedCoordinateBox,
      Real.exp (-(‖periodicIsolatedCoordinateResidual n z‖ ^ 2) / (2 * epsilon ^ 2)) ∂volume ≤
        4 * Real.pi * epsilon ^ 2 := by
  have h := gaussianRectangleMass_of_twoNormalEnergyLower
    (periodicIsolatedCoordinateResidual n) (2 : ℝ) (1 : ℝ) epsilon (1 / 4 : ℝ) (1 / 2 : ℝ)
    (by norm_num) (by norm_num) hepsilon
    (integrableOn_periodicIsolatedCoordinateLikelihood n epsilon)
    (by intro z hz; simpa [periodicIsolatedCoordinateBox] using
      periodicIsolatedCoordinate_energy_lower n (by simpa [periodicIsolatedCoordinateBox] using hz))
  calc
    ∫ z in periodicIsolatedCoordinateBox,
        Real.exp (-(‖periodicIsolatedCoordinateResidual n z‖ ^ 2) / (2 * epsilon ^ 2)) ∂volume ≤
        (2 * Real.sqrt (2 * Real.pi) * epsilon / 2) *
          (2 * Real.sqrt (2 * Real.pi) * epsilon / 1) := by
      simpa only [periodicIsolatedCoordinateBox] using h
    _ = 4 * Real.pi * epsilon ^ 2 := by
      have hpi : 0 ≤ 2 * Real.pi := by positivity
      have hsquare : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt hpi
      calc
        2 * Real.sqrt (2 * Real.pi) * epsilon / 2 *
            (2 * Real.sqrt (2 * Real.pi) * epsilon / 1) =
        2 * (Real.sqrt (2 * Real.pi) ^ 2) * epsilon ^ 2 := by ring
        _ = 4 * Real.pi * epsilon ^ 2 := by rw [hsquare]; ring

/-- The same physical Gaussian branch envelope is valid on the closed
coordinate majorant.  This is the prior factor required to make the local
`epsilon²` estimate summable over the countably many boxes. -/
theorem periodicGaussianPrior_coordinate_le_isolatedBudget {i : ℕ} {z : ℝ × ℝ}
    (hz : z ∈ periodicIsolatedCoordinateBox) :
    periodicGaussianPrior (periodicIsolatedTubeCoordinate (periodicIsolatedIndex i) z) ≤
      Real.exp (1 / 32 : ℝ) * periodicIsolatedGaussianBudget i := by
  have hu : |z.1| ≤ 1 / 4 := abs_le.mpr hz.1
  have hu_sq : z.1 ^ 2 ≤ 1 / 16 := by
    have hsquare := (sq_le_sq₀ (abs_nonneg z.1)
      (by norm_num : 0 ≤ (1 / 4 : ℝ))).mpr hu
    rw [sq_abs] at hsquare
    norm_num at hsquare ⊢
    exact hsquare
  have hxsq : (periodicIsolatedIndex i : ℝ) ^ 2 ≤
      2 * ((periodicIsolatedIndex i : ℝ) + z.1) ^ 2 + 1 / 8 := by
    nlinarith [sq_nonneg ((periodicIsolatedIndex i : ℝ) + z.1 + z.1)]
  unfold periodicGaussianPrior periodicIsolatedGaussianBudget periodicIsolatedTubeCoordinate
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hy : 0 ≤ (1 + z.2) ^ 2 := sq_nonneg _
  linarith

theorem periodicAmbientLikelihood_coordinate_eq
    (n : ℤ) (epsilon : ℝ) (z : ℝ × ℝ) :
    periodicAmbientLikelihood epsilon (periodicIsolatedTubeCoordinate n z) =
      Real.exp (-(‖periodicIsolatedCoordinateResidual n z‖ ^ 2) / (2 * epsilon ^ 2)) := by
  unfold periodicAmbientLikelihood
  rw [← periodicIsolatedCoordinateResidual_sq]

/-- On the real translation chart, the finite-noise density is bounded by
the physical prior envelope times the actual codimension-two likelihood. -/
theorem periodicPosteriorDensity_coordinate_le_isolatedBudget
    (epsilon : ℝ) {i : ℕ} {z : ℝ × ℝ} (hz : z ∈ periodicIsolatedCoordinateBox) :
    periodicPosteriorDensity epsilon (periodicIsolatedTubeCoordinate (periodicIsolatedIndex i) z) ≤
      (Real.exp (1 / 32 : ℝ) * periodicIsolatedGaussianBudget i) *
        Real.exp (-(‖periodicIsolatedCoordinateResidual (periodicIsolatedIndex i) z‖ ^ 2) /
          (2 * epsilon ^ 2)) := by
  unfold periodicPosteriorDensity
  rw [periodicAmbientLikelihood_coordinate_eq]
  apply mul_le_mul_of_nonneg_right (periodicGaussianPrior_coordinate_le_isolatedBudget hz)
  exact Real.exp_nonneg _

theorem continuous_periodicIsolatedCoordinateDensity (epsilon : ℝ) (i : ℕ) :
    Continuous (fun z : ℝ × ℝ =>
      periodicPosteriorDensity epsilon (periodicIsolatedTubeCoordinate (periodicIsolatedIndex i) z)) := by
  unfold periodicPosteriorDensity periodicGaussianPrior periodicAmbientLikelihood
    periodicMixedEnergy periodicMixedForward periodicIsolatedTubeCoordinate
  fun_prop

/-- Local posterior mass on the closed coordinate majorant.  Its coefficient
is the actual prior decay of this branch and its `epsilon²` factor comes from
the proved two-normal integral above. -/
theorem periodicIsolatedCoordinateDensity_mass_le {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (i : ℕ) :
    ∫ z in periodicIsolatedCoordinateBox,
      periodicPosteriorDensity epsilon (periodicIsolatedTubeCoordinate (periodicIsolatedIndex i) z) ∂volume ≤
      (Real.exp (1 / 32 : ℝ) * periodicIsolatedGaussianBudget i) *
        (4 * Real.pi * epsilon ^ 2) := by
  let B : ℝ := Real.exp (1 / 32 : ℝ) * periodicIsolatedGaussianBudget i
  let likelihood : ℝ × ℝ → ℝ := fun z =>
    Real.exp (-(‖periodicIsolatedCoordinateResidual (periodicIsolatedIndex i) z‖ ^ 2) /
      (2 * epsilon ^ 2))
  have hbox : MeasurableSet periodicIsolatedCoordinateBox := measurableSet_Icc.prod measurableSet_Icc
  have hcompact : IsCompact periodicIsolatedCoordinateBox := isCompact_Icc.prod isCompact_Icc
  have hdensity_integrable : IntegrableOn (fun z : ℝ × ℝ =>
      periodicPosteriorDensity epsilon (periodicIsolatedTubeCoordinate (periodicIsolatedIndex i) z))
      periodicIsolatedCoordinateBox volume :=
    (continuous_periodicIsolatedCoordinateDensity epsilon i).continuousOn.integrableOn_compact hcompact
  have hmajorant_integrable : IntegrableOn (fun z : ℝ × ℝ => B * likelihood z)
      periodicIsolatedCoordinateBox volume := by
    have hcontinuous : Continuous (fun z : ℝ × ℝ => B * likelihood z) :=
      continuous_const.mul
        (continuous_periodicIsolatedCoordinateLikelihood (periodicIsolatedIndex i) epsilon)
    exact hcontinuous.continuousOn.integrableOn_compact hcompact
  have hmono :
      (∫ z in periodicIsolatedCoordinateBox,
        periodicPosteriorDensity epsilon (periodicIsolatedTubeCoordinate (periodicIsolatedIndex i) z) ∂volume) ≤
      ∫ z in periodicIsolatedCoordinateBox, B * likelihood z ∂volume := by
    apply setIntegral_mono_on hdensity_integrable hmajorant_integrable hbox
    intro z hz
    simpa [B, likelihood] using periodicPosteriorDensity_coordinate_le_isolatedBudget epsilon hz
  calc
    ∫ z in periodicIsolatedCoordinateBox,
        periodicPosteriorDensity epsilon (periodicIsolatedTubeCoordinate (periodicIsolatedIndex i) z) ∂volume ≤
        ∫ z in periodicIsolatedCoordinateBox, B * likelihood z ∂volume := hmono
    _ = B * (∫ z in periodicIsolatedCoordinateBox, likelihood z ∂volume) := by
      rw [integral_const_mul]
    _ ≤ B * (4 * Real.pi * epsilon ^ 2) := by
      apply mul_le_mul_of_nonneg_left
      · exact periodicIsolatedCoordinateLikelihood_mass_le (periodicIsolatedIndex i) hepsilon
      · dsimp [B]
        exact mul_nonneg (Real.exp_nonneg _) (periodicIsolatedGaussianBudget_nonneg i)
    _ = (Real.exp (1 / 32 : ℝ) * periodicIsolatedGaussianBudget i) *
        (4 * Real.pi * epsilon ^ 2) := by rfl

/-- The coordinate `O(epsilon²)` estimate is an estimate for the literal
physical isolated tube, not merely its translated coordinate majorant.  The
proof first enlarges the open allocated box to the certified closed chart
image, then uses the exact unit-Jacobian COV identity. -/
theorem periodicPosteriorDensity_isolatedTube_mass_le {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (i : ℕ) :
    ∫ x in periodicIsolatedTube (periodicIsolatedIndex i),
      periodicPosteriorDensity epsilon x ∂volume ≤
      (Real.exp (1 / 32 : ℝ) * periodicIsolatedGaussianBudget i) *
        (4 * Real.pi * epsilon ^ 2) := by
  calc
    ∫ x in periodicIsolatedTube (periodicIsolatedIndex i),
        periodicPosteriorDensity epsilon x ∂volume ≤
        ∫ x in periodicIsolatedTubeCoordinate (periodicIsolatedIndex i) ''
          periodicIsolatedCoordinateBox, periodicPosteriorDensity epsilon x ∂volume := by
      apply setIntegral_mono_set (integrable_periodicPosteriorDensity epsilon).integrableOn
      · exact Filter.Eventually.of_forall fun x => periodicPosteriorDensity_nonneg epsilon x
      · exact Filter.Eventually.of_forall fun x hx =>
          periodicIsolatedTube_subset_coordinateBoxImage (periodicIsolatedIndex i) hx
    _ = ∫ z in periodicIsolatedCoordinateBox,
        periodicPosteriorDensity epsilon
          (periodicIsolatedTubeCoordinate (periodicIsolatedIndex i) z) ∂volume :=
      integralOn_periodicIsolatedTubeImage_eq_comp (periodicIsolatedIndex i)
        periodicIsolatedCoordinateBox (measurableSet_Icc.prod measurableSet_Icc)
        (periodicPosteriorDensity epsilon)
    _ ≤ (Real.exp (1 / 32 : ℝ) * periodicIsolatedGaussianBudget i) *
        (4 * Real.pi * epsilon ^ 2) :=
      periodicIsolatedCoordinateDensity_mass_le hepsilon i

/-- The countably many physical isolated boxes are actually disjoint under
the project's concrete integer enumeration; this is the hypothesis needed to
sum real ambient integrals rather than a symbolic list of branch bounds. -/
theorem periodicIsolatedTube_pairwise_disjoint :
    Pairwise (Function.onFun Disjoint (fun i : ℕ =>
      periodicIsolatedTube (periodicIsolatedIndex i))) := by
  intro i j hij
  apply periodicIsolatedTube_disjoint
  intro hindex
  apply hij
  simpa only [periodicIsolatedIndex] using Equiv.intEquivNat.symm.injective hindex

/-- The actual union of the countably many isolated physical boxes has an
`O(epsilon²)` posterior-density mass with a **derived summable** Gaussian
coefficient.  This is the missing countable COV step: it combines exact
ambient COV, physical disjointness, and the real branch-position prior rather
than assuming a summable tube-mass field. -/
theorem periodicPosteriorDensity_iUnion_isolatedTubes_mass_le {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    ∫ x in (⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex i)),
      periodicPosteriorDensity epsilon x ∂volume ≤
      (Real.exp (1 / 32 : ℝ) * ∑' i : ℕ, periodicIsolatedGaussianBudget i) *
        (4 * Real.pi * epsilon ^ 2) := by
  have hbudget : Summable (fun i : ℕ =>
      (Real.exp (1 / 32 : ℝ) * periodicIsolatedGaussianBudget i) *
        (4 * Real.pi * epsilon ^ 2)) :=
    (summable_periodicIsolatedGaussianBudget.mul_left (Real.exp (1 / 32 : ℝ))).mul_right _
  have hmass : Summable (fun i : ℕ =>
      ∫ x in periodicIsolatedTube (periodicIsolatedIndex i),
        periodicPosteriorDensity epsilon x ∂volume) :=
    hbudget.of_nonneg_of_le
      (fun i => integral_nonneg fun x => periodicPosteriorDensity_nonneg epsilon x)
      (fun i => periodicPosteriorDensity_isolatedTube_mass_le hepsilon i)
  rw [integral_iUnion
    (fun i => measurableSet_periodicIsolatedTube (periodicIsolatedIndex i))
    periodicIsolatedTube_pairwise_disjoint
    (integrable_periodicPosteriorDensity epsilon).integrableOn]
  calc
    ∑' i : ℕ, ∫ x in periodicIsolatedTube (periodicIsolatedIndex i),
        periodicPosteriorDensity epsilon x ∂volume ≤
        ∑' i : ℕ, (Real.exp (1 / 32 : ℝ) * periodicIsolatedGaussianBudget i) *
          (4 * Real.pi * epsilon ^ 2) :=
      hmass.tsum_le_tsum
        (fun i => periodicPosteriorDensity_isolatedTube_mass_le hepsilon i) hbudget
    _ = (Real.exp (1 / 32 : ℝ) * ∑' i : ℕ, periodicIsolatedGaussianBudget i) *
        (4 * Real.pi * epsilon ^ 2) := by
      calc
        ∑' i : ℕ, (Real.exp (1 / 32 : ℝ) * periodicIsolatedGaussianBudget i) *
            (4 * Real.pi * epsilon ^ 2) =
            (∑' i : ℕ, Real.exp (1 / 32 : ℝ) * periodicIsolatedGaussianBudget i) *
              (4 * Real.pi * epsilon ^ 2) :=
          (summable_periodicIsolatedGaussianBudget.mul_left
            (Real.exp (1 / 32 : ℝ))).tsum_mul_right _
        _ = (Real.exp (1 / 32 : ℝ) * ∑' i : ℕ, periodicIsolatedGaussianBudget i) *
            (4 * Real.pi * epsilon ^ 2) := by
          rw [(summable_periodicIsolatedGaussianBudget.tsum_mul_left
            (Real.exp (1 / 32 : ℝ)))]

/-- Once the codimension-one sheet supplies the real evidence lower bound,
the whole countable isolated family is only `O(epsilon)` in normalized
posterior mass. -/
theorem periodicPosteriorWeight_iUnion_isolatedTubes_mass_le_linear {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hepsilon_half : epsilon ≤ 1 / 2) :
    ∫ x in (⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex i)),
      periodicPosteriorWeight epsilon x ∂volume ≤
      ((Real.exp (1 / 32 : ℝ) * ∑' i : ℕ, periodicIsolatedGaussianBudget i) *
        (4 * Real.pi) / (2 * Real.exp (-(15 / 8 : ℝ)))) * epsilon := by
  have hmass := periodicPosteriorDensity_iUnion_isolatedTubes_mass_le hepsilon
  have hevidence := periodicEvidence_lower_linear hepsilon hepsilon_half
  have hevidence_pos : 0 < periodicEvidence epsilon := periodicEvidence_pos epsilon
  have hfactor_nonneg : 0 ≤
      (Real.exp (1 / 32 : ℝ) * ∑' i : ℕ, periodicIsolatedGaussianBudget i) *
        (4 * Real.pi * epsilon ^ 2) := by
    apply mul_nonneg
    · apply mul_nonneg
      · exact Real.exp_nonneg _
      · exact tsum_nonneg fun i => periodicIsolatedGaussianBudget_nonneg i
    · positivity
  calc
    ∫ x in (⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex i)),
        periodicPosteriorWeight epsilon x ∂volume =
        (∫ x in (⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex i)),
          periodicPosteriorDensity epsilon x ∂volume) / periodicEvidence epsilon := by
      unfold periodicPosteriorWeight
      rw [integral_div]
    _ ≤ ((Real.exp (1 / 32 : ℝ) * ∑' i : ℕ, periodicIsolatedGaussianBudget i) *
        (4 * Real.pi * epsilon ^ 2)) / periodicEvidence epsilon :=
      div_le_div_of_nonneg_right hmass hevidence_pos.le
    _ ≤ ((Real.exp (1 / 32 : ℝ) * ∑' i : ℕ, periodicIsolatedGaussianBudget i) *
        (4 * Real.pi * epsilon ^ 2)) /
          (2 * epsilon * Real.exp (-(15 / 8 : ℝ))) :=
      div_le_div_of_nonneg_left hfactor_nonneg (by positivity) hevidence
    _ = ((Real.exp (1 / 32 : ℝ) * ∑' i : ℕ, periodicIsolatedGaussianBudget i) *
        (4 * Real.pi) / (2 * Real.exp (-(15 / 8 : ℝ)))) * epsilon := by
      field_simp [ne_of_gt hepsilon, ne_of_gt (Real.exp_pos (-(15 / 8 : ℝ)))]

/-- The normalized posterior cannot retain mass on the countable
codimension-two isolated family.  This is a real posterior conclusion, not a
statement about an unnormalized coefficient series. -/
theorem periodicPosteriorWeight_iUnion_isolatedTubes_mass_tendsto_zero :
    Tendsto (fun epsilon : ℝ =>
      ∫ x in (⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex i)),
        periodicPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ ∫ x in (⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex i)),
        periodicPosteriorWeight epsilon x ∂volume := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact integral_nonneg fun x => periodicPosteriorWeight_nonneg epsilon x
  have hupper : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x in (⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex i)),
        periodicPosteriorWeight epsilon x ∂volume) ≤
        ((Real.exp (1 / 32 : ℝ) * ∑' i : ℕ, periodicIsolatedGaussianBudget i) *
          (4 * Real.pi) / (2 * Real.exp (-(15 / 8 : ℝ)))) * epsilon := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
      with epsilon hepsilon
    exact periodicPosteriorWeight_iUnion_isolatedTubes_mass_le_linear
      hepsilon.1 hepsilon.2
  have hlim : Tendsto (fun epsilon : ℝ =>
      ((Real.exp (1 / 32 : ℝ) * ∑' i : ℕ, periodicIsolatedGaussianBudget i) *
        (4 * Real.pi) / (2 * Real.exp (-(15 / 8 : ℝ)))) * epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_id.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)))
  exact squeeze_zero' hnonneg hupper hlim

end

#print axioms VPSP.P1PeriodicMixedCodimensionGaussianTail.periodicEvidence_lower_linear
#print axioms VPSP.P1PeriodicMixedCodimensionGaussianTail.rescaled_periodicCemeteryDensity_mass_tendsto_zero
#print axioms VPSP.P1PeriodicMixedCodimensionGaussianTail.periodicPosteriorWeight_cemetery_mass_tendsto_zero
#print axioms VPSP.P1PeriodicMixedCodimensionGaussianTail.summable_periodicIsolatedGaussianBudget
#print axioms VPSP.P1PeriodicMixedCodimensionGaussianTail.periodicGaussianPrior_le_isolatedBudget
#print axioms VPSP.P1PeriodicMixedCodimensionGaussianTail.periodicPosteriorDensity_isolatedTube_mass_le
#print axioms VPSP.P1PeriodicMixedCodimensionGaussianTail.periodicPosteriorDensity_iUnion_isolatedTubes_mass_le
#print axioms VPSP.P1PeriodicMixedCodimensionGaussianTail.periodicPosteriorWeight_iUnion_isolatedTubes_mass_tendsto_zero
