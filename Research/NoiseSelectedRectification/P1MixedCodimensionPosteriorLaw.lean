import Research.NoiseSelectedRectification.P1MixedCodimensionPolynomialWitness
import Research.NoiseSelectedRectification.P1ActualPosteriorAssembly

/-!
# Normal-coordinate posterior-law concentration for the mixed-codimension witness

The polynomial witness already proves that the isolated codimension-two tube
and the physical outside region have vanishing *normalized* mass.  This file
adds the missing reassembly inside the codimension-one sheet window: every
fixed positive normal-width tube captures asymptotically all posterior mass.

This is a posterior-law statement for the normal-coordinate pushforward, not
a claim of a full tangential limiting law.  The latter would require a sharp
rescaled likelihood/evidence asymptotic along the noncompact sheet.
-/

namespace VPSP.P1MixedCodimensionPosteriorLaw

open Filter Topology MeasureTheory Set
open VPSP.P1MixedCodimensionPolynomialWitness

noncomputable section

/-- A literal normal tube around the noncompact sheet `y = 0`. -/
def sheetNormalTube (delta : ℝ) : Set (ℝ × ℝ) :=
  Set.univ ×ˢ Icc (-delta) delta

/-- The part of the fixed half-width sheet tube lying outside a smaller
normal tube. -/
def sheetNormalBand (delta : ℝ) : Set (ℝ × ℝ) :=
  sheetHalfTube \ sheetNormalTube delta

/-- The error of a scalar normal-coordinate observable from its selected
sheet value.  This is a genuine ambient observable evaluated against the
actual normalized posterior, not a surrogate normal profile. -/
def normalCoordinateTestGap (test : ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  test x.2 - test 0

theorem continuous_normalCoordinateTestGap
    (test : ℝ → ℝ) (hcontinuous : Continuous test) :
    Continuous (normalCoordinateTestGap test) := by
  unfold normalCoordinateTestGap
  exact (hcontinuous.comp continuous_snd).sub continuous_const

/-- A uniform bound on a normal-coordinate test gives the corresponding
uniform bound on its error from the selected normal value. -/
theorem norm_normalCoordinateTestGap_le_two_mul
    (test : ℝ → ℝ) (bound : ℝ) (hbound : ∀ y : ℝ, ‖test y‖ ≤ bound)
    (x : ℝ × ℝ) :
    ‖normalCoordinateTestGap test x‖ ≤ 2 * bound := by
  unfold normalCoordinateTestGap
  calc
    ‖test x.2 - test 0‖ ≤ ‖test x.2‖ + ‖test 0‖ := norm_sub_le _ _
    _ ≤ bound + bound := add_le_add (hbound x.2) (hbound 0)
    _ = 2 * bound := by ring

/-- Bounded continuous normal-coordinate gaps are integrable against every
finite-noise posterior.  This lets later tube/complement identities use the
literal normalized density rather than an informal probability notation. -/
theorem integrable_normalCoordinateTestGap_mul_mixedPosteriorWeight
    (epsilon : ℝ) (test : ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ y : ℝ, ‖test y‖ ≤ bound) :
    Integrable (fun x : ℝ × ℝ =>
      normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x) volume := by
  have hweight_continuous : Continuous (mixedPosteriorWeight epsilon) := by
    unfold mixedPosteriorWeight
    exact (continuous_mixedPosteriorDensity epsilon).div_const _
  have hmeas : AEStronglyMeasurable (fun x : ℝ × ℝ =>
      normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x) volume :=
    ((continuous_normalCoordinateTestGap test hcontinuous).mul
      hweight_continuous).aestronglyMeasurable
  refine Integrable.mono'
    ((integrable_mixedPosteriorWeight epsilon).const_mul (2 * bound)) hmeas ?_
  filter_upwards with x
  rw [norm_mul, Real.norm_of_nonneg (mixedPosteriorWeight_nonneg epsilon x)]
  exact mul_le_mul_of_nonneg_right
    (norm_normalCoordinateTestGap_le_two_mul test bound hbound x)
    (mixedPosteriorWeight_nonneg epsilon x)

theorem measurableSet_sheetNormalTube (delta : ℝ) :
    MeasurableSet (sheetNormalTube delta) :=
  MeasurableSet.univ.prod measurableSet_Icc

theorem measurableSet_sheetNormalBand (delta : ℝ) :
    MeasurableSet (sheetNormalBand delta) :=
  (MeasurableSet.univ.prod measurableSet_Icc).diff
    (measurableSet_sheetNormalTube delta)

/-- The genuine polynomial residual has a positive energy barrier on every
fixed-width sheet-normal band.  This keeps the tangential coordinate and the
full nonlinear energy; it is not a chartwise Gaussian surrogate. -/
theorem mixedEnergy_lower_bound_on_sheetNormalBand
    {delta : ℝ} (hdelta : 0 ≤ delta) {x : ℝ × ℝ}
    (hx : x ∈ sheetNormalBand delta) :
    delta ^ 2 / 4 ≤ mixedEnergy x := by
  have hhalf : |x.2| ≤ 1 / 2 := by
    exact abs_le.mpr hx.1.2
  have hnot_small : ¬ |x.2| ≤ delta := by
    intro hsmall
    apply hx.2
    constructor
    · exact Set.mem_univ _
    · exact abs_le.mp hsmall
  have hdelta_le_abs : delta ≤ |x.2| :=
    le_of_lt (lt_of_not_ge hnot_small)
  have hsq : delta ^ 2 ≤ x.2 ^ 2 := by
    have habs_sq : delta ^ 2 ≤ |x.2| ^ 2 :=
      (sq_le_sq₀ hdelta (abs_nonneg x.2)).mpr hdelta_le_abs
    simpa [sq_abs] using habs_sq
  have hnormal : x.2 ^ 2 * (x.1 ^ 2 + 1 / 4) ≤ mixedEnergy x :=
    sheet_energy_lower_bound hhalf
  calc
    delta ^ 2 / 4 = delta ^ 2 * (1 / 4 : ℝ) := by ring
    _ ≤ x.2 ^ 2 * (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right hsq (by norm_num)
    _ ≤ x.2 ^ 2 * (x.1 ^ 2 + 1 / 4) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg x.2)
      nlinarith [sq_nonneg x.1]
    _ ≤ mixedEnergy x := hnormal

/-- A lower bound on the actual residual energy gives the corresponding
ambient Gaussian-likelihood suppression. -/
theorem ambientLikelihood_le_of_mixedEnergy_lower
    {epsilon a : ℝ} (hepsilon : 0 < epsilon) {x : ℝ × ℝ}
    (henergy : a ≤ mixedEnergy x) :
    ambientLikelihood epsilon x ≤ Real.exp (-a / (2 * epsilon ^ 2)) := by
  unfold ambientLikelihood
  apply Real.exp_le_exp.mpr
  have hden : 0 < 2 * epsilon ^ 2 := by positivity
  have hquotient : a / (2 * epsilon ^ 2) ≤
      mixedEnergy x / (2 * epsilon ^ 2) :=
    div_le_div_of_nonneg_right henergy hden.le
  calc
    -(mixedEnergy x) / (2 * epsilon ^ 2) =
        -(mixedEnergy x / (2 * epsilon ^ 2)) := by ring
    _ ≤ -(a / (2 * epsilon ^ 2)) := neg_le_neg hquotient
    _ = -a / (2 * epsilon ^ 2) := by ring

/-- The unnormalized posterior mass in a fixed sheet-normal band is bounded
by an explicitly retained Gaussian barrier times the true prior mass. -/
theorem mixedPosteriorDensity_sheetNormalBand_mass_le
    {delta epsilon : ℝ} (hdelta : 0 ≤ delta) (hepsilon : 0 < epsilon) :
    ∫ x in sheetNormalBand delta, mixedPosteriorDensity epsilon x ∂volume ≤
      Real.exp (-(delta ^ 2 / 4) / (2 * epsilon ^ 2)) *
        ∫ x : ℝ × ℝ, gaussianPrior x ∂volume := by
  let tail : ℝ := Real.exp (-(delta ^ 2 / 4) / (2 * epsilon ^ 2))
  have hdensity : IntegrableOn (mixedPosteriorDensity epsilon)
      (sheetNormalBand delta) volume :=
    (integrable_mixedPosteriorDensity epsilon).integrableOn
  have hmajorant : IntegrableOn (fun x : ℝ × ℝ => tail * gaussianPrior x)
      (sheetNormalBand delta) volume :=
    (integrable_gaussianPrior.const_mul tail).integrableOn
  have hpointwise : ∀ x ∈ sheetNormalBand delta,
      mixedPosteriorDensity epsilon x ≤ tail * gaussianPrior x := by
    intro x hx
    unfold mixedPosteriorDensity
    calc
      gaussianPrior x * ambientLikelihood epsilon x ≤ gaussianPrior x * tail := by
        apply mul_le_mul_of_nonneg_left
          (ambientLikelihood_le_of_mixedEnergy_lower hepsilon
            (mixedEnergy_lower_bound_on_sheetNormalBand hdelta hx))
          (gaussianPrior_nonneg x)
      _ = tail * gaussianPrior x := by ring
  calc
    ∫ x in sheetNormalBand delta, mixedPosteriorDensity epsilon x ∂volume ≤
        ∫ x in sheetNormalBand delta, tail * gaussianPrior x ∂volume :=
      setIntegral_mono_on hdensity hmajorant (measurableSet_sheetNormalBand delta) hpointwise
    _ = tail * (∫ x in sheetNormalBand delta, gaussianPrior x ∂volume) := by
      rw [integral_const_mul]
    _ ≤ tail * (∫ x : ℝ × ℝ, gaussianPrior x ∂volume) := by
      apply mul_le_mul_of_nonneg_left
      · apply setIntegral_le_integral integrable_gaussianPrior
        exact ae_of_all volume fun x => gaussianPrior_nonneg x
      · exact Real.exp_nonneg _
    _ = Real.exp (-(delta ^ 2 / 4) / (2 * epsilon ^ 2)) *
          ∫ x : ℝ × ℝ, gaussianPrior x ∂volume := by rfl

/-- After normalization by the actual evidence, the fixed-width normal band
has a super-polynomial small-noise bound. The denominator is the genuine
codimension-one evidence lower bound, not an assumed leading coefficient. -/
theorem mixedPosteriorWeight_sheetNormalBand_mass_le_tail
    {delta epsilon : ℝ} (hdelta : 0 < delta)
    (hepsilon : 0 < epsilon) (hepsilon_half : epsilon ≤ 1 / 2) :
    ∫ x in sheetNormalBand delta, mixedPosteriorWeight epsilon x ∂volume ≤
      ((∫ x : ℝ × ℝ, gaussianPrior x ∂volume) /
        (2 * Real.exp (-(3 / 2 : ℝ)))) *
        (epsilon⁻¹ * Real.exp (-(delta ^ 2 / 8 : ℝ) * epsilon⁻¹ ^ 2)) := by
  have hmass := mixedPosteriorDensity_sheetNormalBand_mass_le hdelta.le hepsilon
  have hevidence := mixedEvidence_lower_linear hepsilon hepsilon_half
  have hevidence_pos : 0 < mixedEvidence epsilon := mixedEvidence_pos epsilon
  have hprior_mass : 0 ≤ ∫ x : ℝ × ℝ, gaussianPrior x ∂volume :=
    integral_nonneg fun x => gaussianPrior_nonneg x
  have hlower_pos : 0 < 2 * epsilon * Real.exp (-(3 / 2 : ℝ)) := by positivity
  have htail_nonneg : 0 ≤ Real.exp (-(delta ^ 2 / 4) / (2 * epsilon ^ 2)) :=
    Real.exp_nonneg _
  have htail_eq :
      Real.exp (-(delta ^ 2 / 4) / (2 * epsilon ^ 2)) =
        Real.exp (-(delta ^ 2 / 8 : ℝ) * epsilon⁻¹ ^ 2) := by
    congr 1
    field_simp [ne_of_gt hepsilon]
    ring
  calc
    ∫ x in sheetNormalBand delta, mixedPosteriorWeight epsilon x ∂volume =
        (∫ x in sheetNormalBand delta, mixedPosteriorDensity epsilon x ∂volume) /
          mixedEvidence epsilon := by
      unfold mixedPosteriorWeight
      rw [integral_div]
    _ ≤ (Real.exp (-(delta ^ 2 / 4) / (2 * epsilon ^ 2)) *
          ∫ x : ℝ × ℝ, gaussianPrior x ∂volume) / mixedEvidence epsilon :=
      div_le_div_of_nonneg_right hmass hevidence_pos.le
    _ ≤ (Real.exp (-(delta ^ 2 / 4) / (2 * epsilon ^ 2)) *
          ∫ x : ℝ × ℝ, gaussianPrior x ∂volume) /
          (2 * epsilon * Real.exp (-(3 / 2 : ℝ))) :=
      div_le_div_of_nonneg_left (mul_nonneg htail_nonneg hprior_mass) hlower_pos hevidence
    _ = ((∫ x : ℝ × ℝ, gaussianPrior x ∂volume) /
          (2 * Real.exp (-(3 / 2 : ℝ)))) *
          (epsilon⁻¹ * Real.exp (-(delta ^ 2 / 8 : ℝ) * epsilon⁻¹ ^ 2)) := by
      rw [htail_eq]
      field_simp [ne_of_gt hepsilon, ne_of_gt (Real.exp_pos (-(3 / 2 : ℝ)))]

/-- The elementary super-polynomial scale which appears after division by
the codimension-one evidence tends to zero at positive small noise. -/
theorem tendsto_inv_mul_exp_neg_inv_sq
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ * Real.exp (-a * epsilon⁻¹ ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hreference : Tendsto (fun r : ℝ => Real.exp (-(1 / 2 : ℝ) * r))
      atTop (𝓝 0) := by
    exact Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-(1 / 2 : ℝ) < 0)))
  have hpoly : Tendsto (fun r : ℝ =>
      r ^ (1 : ℕ) * Real.exp (-a * r ^ 2)) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun r : ℝ =>
        r ^ (1 : ℝ) * Real.exp (-a * r ^ 2)) atTop (𝓝 0) :=
      (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg
        (s := (1 : ℝ)) ha).tendsto_zero_of_tendsto hreference
    simpa using hrpow
  have htail := hpoly.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  simpa [Function.comp_def] using htail

/-- The actual normalized posterior gives vanishing mass to every fixed
positive-width sheet-normal band. -/
theorem mixedPosteriorWeight_sheetNormalBand_mass_tendsto_zero
    {delta : ℝ} (hdelta : 0 < delta) :
    Tendsto (fun epsilon : ℝ =>
      ∫ x in sheetNormalBand delta, mixedPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ ∫ x in sheetNormalBand delta, mixedPosteriorWeight epsilon x ∂volume := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact integral_nonneg fun x => mixedPosteriorWeight_nonneg epsilon x
  have hupper : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x in sheetNormalBand delta, mixedPosteriorWeight epsilon x ∂volume) ≤
        ((∫ x : ℝ × ℝ, gaussianPrior x ∂volume) /
          (2 * Real.exp (-(3 / 2 : ℝ)))) *
          (epsilon⁻¹ * Real.exp (-(delta ^ 2 / 8 : ℝ) * epsilon⁻¹ ^ 2)) := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
      with epsilon hepsilon
    exact mixedPosteriorWeight_sheetNormalBand_mass_le_tail
      hdelta hepsilon.1 hepsilon.2
  have hscale := tendsto_inv_mul_exp_neg_inv_sq
    (show 0 < delta ^ 2 / 8 by positivity : 0 < (delta ^ 2 / 8 : ℝ))
  have hlimit : Tendsto (fun epsilon : ℝ =>
      ((∫ x : ℝ × ℝ, gaussianPrior x ∂volume) /
        (2 * Real.exp (-(3 / 2 : ℝ)))) *
        (epsilon⁻¹ * Real.exp (-(delta ^ 2 / 8 : ℝ) * epsilon⁻¹ ^ 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hscale.const_mul
      ((∫ x : ℝ × ℝ, gaussianPrior x ∂volume) /
        (2 * Real.exp (-(3 / 2 : ℝ))))
  exact squeeze_zero' hnonneg hupper hlimit

/-- The complement of any sheet-normal tube is reassembled without double
counting: a point is either in the fixed half tube (hence in its normal band)
or in the already-controlled half-tube complement. -/
theorem sheetNormalTube_compl_subset_band_union_sheetHalfTube_compl
    (delta : ℝ) :
    (sheetNormalTube delta)ᶜ ⊆ sheetNormalBand delta ∪ sheetHalfTubeᶜ := by
  intro x hx
  by_cases hhalf : x ∈ sheetHalfTube
  · left
    exact ⟨hhalf, hx⟩
  · right
    exact hhalf

/-- A reusable union bound for the normalized posterior. It first removes the
overlap from the second physical region, so this is not an invalid sum of two
branch densities. -/
theorem mixedPosteriorWeight_setIntegral_union_le
    (epsilon : ℝ) (s t : Set (ℝ × ℝ))
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ∫ x in s ∪ t, mixedPosteriorWeight epsilon x ∂volume ≤
      (∫ x in s, mixedPosteriorWeight epsilon x ∂volume) +
        ∫ x in t, mixedPosteriorWeight epsilon x ∂volume := by
  let density : ℝ × ℝ → ℝ := mixedPosteriorWeight epsilon
  have hdensity : Integrable density volume := integrable_mixedPosteriorWeight epsilon
  have hnonneg : ∀ x, 0 ≤ density x := fun x => mixedPosteriorWeight_nonneg epsilon x
  have hset_eq : s ∪ t = s ∪ (t \ s) := by
    ext x
    simp
  calc
    ∫ x in s ∪ t, mixedPosteriorWeight epsilon x ∂volume =
        ∫ x in s ∪ t, density x ∂volume := by rfl
    _ = ∫ x in s ∪ (t \ s), density x ∂volume := by rw [← hset_eq]
    _ = (∫ x in s, density x ∂volume) + ∫ x in t \ s, density x ∂volume := by
      exact MeasureTheory.setIntegral_union Set.disjoint_sdiff_right (ht.diff hs)
        hdensity.integrableOn hdensity.integrableOn
    _ ≤ (∫ x in s, density x ∂volume) + ∫ x in t, density x ∂volume := by
      apply add_le_add_right
      apply setIntegral_mono_set hdensity.integrableOn
      · exact Filter.Eventually.of_forall hnonneg
      · exact Filter.Eventually.of_forall fun x hx => hx.1
    _ = (∫ x in s, mixedPosteriorWeight epsilon x ∂volume) +
          ∫ x in t, mixedPosteriorWeight epsilon x ∂volume := by rfl

/-- **Normal-coordinate posterior concentration.** For every fixed positive
normal width, the full normalized posterior mass outside that tube vanishes.
This reassembles the band, isolated, and physical-outside estimates and is
strictly stronger than control of one fixed branch mass. -/
theorem mixedPosteriorWeight_sheetNormalTube_compl_mass_tendsto_zero
    {delta : ℝ} (hdelta : 0 < delta) :
    Tendsto (fun epsilon : ℝ =>
      ∫ x in (sheetNormalTube delta)ᶜ, mixedPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ ∫ x in (sheetNormalTube delta)ᶜ,
        mixedPosteriorWeight epsilon x ∂volume := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact integral_nonneg fun x => mixedPosteriorWeight_nonneg epsilon x
  have hupper : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x in (sheetNormalTube delta)ᶜ,
        mixedPosteriorWeight epsilon x ∂volume) ≤
        (∫ x in sheetNormalBand delta, mixedPosteriorWeight epsilon x ∂volume) +
          ∫ x in sheetHalfTubeᶜ, mixedPosteriorWeight epsilon x ∂volume := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    calc
      ∫ x in (sheetNormalTube delta)ᶜ,
          mixedPosteriorWeight epsilon x ∂volume ≤
          ∫ x in sheetNormalBand delta ∪ sheetHalfTubeᶜ,
            mixedPosteriorWeight epsilon x ∂volume := by
        apply setIntegral_mono_set
          (integrable_mixedPosteriorWeight epsilon).integrableOn
        · exact Filter.Eventually.of_forall fun x => mixedPosteriorWeight_nonneg epsilon x
        · exact Filter.Eventually.of_forall fun x hx =>
            sheetNormalTube_compl_subset_band_union_sheetHalfTube_compl delta hx
      _ ≤ (∫ x in sheetNormalBand delta, mixedPosteriorWeight epsilon x ∂volume) +
            ∫ x in sheetHalfTubeᶜ, mixedPosteriorWeight epsilon x ∂volume :=
        mixedPosteriorWeight_setIntegral_union_le epsilon
          (sheetNormalBand delta) sheetHalfTubeᶜ
          (measurableSet_sheetNormalBand delta)
          ((MeasurableSet.univ.prod measurableSet_Icc).compl)
  have hlimit : Tendsto (fun epsilon : ℝ =>
      (∫ x in sheetNormalBand delta, mixedPosteriorWeight epsilon x ∂volume) +
        ∫ x in sheetHalfTubeᶜ, mixedPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (mixedPosteriorWeight_sheetNormalBand_mass_tendsto_zero hdelta).add
      mixedPosteriorWeight_sheetHalfTube_compl_mass_tendsto_zero
  exact squeeze_zero' hnonneg hupper hlimit

/-- On a fixed normal tube, a locally small observable gap is controlled by
its local modulus times the literal posterior mass of that tube. -/
theorem norm_setIntegral_normalCoordinateTestGap_mul_le_on_sheetNormalTube
    (epsilon delta eta : ℝ) (test : ℝ → ℝ)
    (hlocal : ∀ x ∈ sheetNormalTube delta,
      ‖normalCoordinateTestGap test x‖ ≤ eta) :
    ‖∫ x in sheetNormalTube delta,
      normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x ∂volume‖ ≤
      eta * ∫ x in sheetNormalTube delta, mixedPosteriorWeight epsilon x ∂volume := by
  let restricted : Measure (ℝ × ℝ) := volume.restrict (sheetNormalTube delta)
  have hmajorant : Integrable (fun x : ℝ × ℝ =>
      eta * mixedPosteriorWeight epsilon x) restricted :=
    (integrable_mixedPosteriorWeight epsilon).integrableOn.const_mul eta
  have hnorm : ∀ᵐ x ∂restricted,
      ‖normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x‖ ≤
        eta * mixedPosteriorWeight epsilon x := by
    filter_upwards [ae_restrict_mem (measurableSet_sheetNormalTube delta)] with x hx
    rw [norm_mul, Real.norm_of_nonneg (mixedPosteriorWeight_nonneg epsilon x)]
    exact mul_le_mul_of_nonneg_right (hlocal x hx)
      (mixedPosteriorWeight_nonneg epsilon x)
  change ‖∫ x, normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x ∂restricted‖ ≤
    eta * ∫ x, mixedPosteriorWeight epsilon x ∂restricted
  calc
    ‖∫ x, normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x ∂restricted‖ ≤
        ∫ x, eta * mixedPosteriorWeight epsilon x ∂restricted :=
      MeasureTheory.norm_integral_le_of_norm_le hmajorant hnorm
    _ = eta * ∫ x, mixedPosteriorWeight epsilon x ∂restricted :=
      MeasureTheory.integral_const_mul eta _

/-- The normalized posterior mass of every measurable region is at most one.
Writing this separately keeps the local observable estimate tied to the
actual evidence normalization. -/
theorem mixedPosteriorWeight_set_mass_le_one
    (epsilon : ℝ) (s : Set (ℝ × ℝ)) :
    ∫ x in s, mixedPosteriorWeight epsilon x ∂volume ≤ 1 := by
  calc
    ∫ x in s, mixedPosteriorWeight epsilon x ∂volume ≤
        ∫ x : ℝ × ℝ, mixedPosteriorWeight epsilon x ∂volume := by
      apply setIntegral_le_integral (integrable_mixedPosteriorWeight epsilon)
      exact Filter.Eventually.of_forall fun x => mixedPosteriorWeight_nonneg epsilon x
    _ = 1 := integral_mixedPosteriorWeight_eq_one epsilon

/-- The local normal-tube bound becomes an absolute error bound only after
the true posterior normalization is used. -/
theorem norm_setIntegral_normalCoordinateTestGap_mul_le_on_sheetNormalTube_one
    (epsilon delta eta : ℝ) (heta : 0 ≤ eta) (test : ℝ → ℝ)
    (hlocal : ∀ x ∈ sheetNormalTube delta,
      ‖normalCoordinateTestGap test x‖ ≤ eta) :
    ‖∫ x in sheetNormalTube delta,
      normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x ∂volume‖ ≤ eta := by
  calc
    ‖∫ x in sheetNormalTube delta,
        normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x ∂volume‖ ≤
        eta * ∫ x in sheetNormalTube delta, mixedPosteriorWeight epsilon x ∂volume :=
      norm_setIntegral_normalCoordinateTestGap_mul_le_on_sheetNormalTube
        epsilon delta eta test hlocal
    _ ≤ eta * 1 := by
      exact mul_le_mul_of_nonneg_left
        (mixedPosteriorWeight_set_mass_le_one epsilon (sheetNormalTube delta)) heta
    _ = eta := mul_one eta

/-- The tube-complement scalar law transfers to every bounded normal test
gap through the actual posterior density.  This is the complement half of
the normal-coordinate law; no tangential limiting distribution is assumed. -/
theorem setIntegral_normalCoordinateTestGap_mul_sheetNormalTube_compl_tendsto_zero
    {delta : ℝ} (hdelta : 0 < delta)
    (test : ℝ → ℝ) (bound : ℝ) (hbound : ∀ y : ℝ, ‖test y‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ =>
      ∫ x in (sheetNormalTube delta)ᶜ,
        normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  exact VPSP.P1ActualPosteriorAssembly.setIntegral_test_mul_tendsto_zero_of_scalarComplement
    volume (fun _ : ℝ => (sheetNormalTube delta)ᶜ) (normalCoordinateTestGap test)
    mixedPosteriorWeight (2 * bound)
    (fun x => norm_normalCoordinateTestGap_le_two_mul test bound hbound x)
    (Filter.Eventually.of_forall fun epsilon x =>
      mixedPosteriorWeight_nonneg epsilon x)
    (Filter.Eventually.of_forall fun epsilon =>
      (integrable_mixedPosteriorWeight epsilon).integrableOn)
    (mixedPosteriorWeight_sheetNormalTube_compl_mass_tendsto_zero hdelta)

/-- **Normal-coordinate observable law.** Every bounded continuous test of
the sheet-normal coordinate has vanishing posterior error from its value at
zero.  The proof splits the *actual* normalized posterior into a shrinking
continuous tube contribution and a vanishing literal complement; it makes no
claim about the unscaled tangential coordinate. -/
theorem normalCoordinateTestGap_integral_tendsto_zero
    (test : ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ y : ℝ, ‖test y‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ =>
      ∫ x : ℝ × ℝ,
        normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun eta heta => ?_
  obtain ⟨delta, hdelta_pos, hdelta⟩ := Metric.continuousAt_iff.mp
    hcontinuous.continuousAt (eta / 2) (by linarith)
  have hhalf_delta_pos : 0 < delta / 2 := by linarith
  have hcomplement :=
    setIntegral_normalCoordinateTestGap_mul_sheetNormalTube_compl_tendsto_zero
      hhalf_delta_pos test bound hbound
  have hcomplement_small : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      dist (∫ x in (sheetNormalTube (delta / 2))ᶜ,
        normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x ∂volume) 0 < eta / 2 :=
    (Metric.tendsto_nhds.mp hcomplement) (eta / 2) (by linarith)
  filter_upwards [hcomplement_small] with epsilon hepsilon
  have hlocal : ∀ x ∈ sheetNormalTube (delta / 2),
      ‖normalCoordinateTestGap test x‖ ≤ eta / 2 := by
    intro x hx
    have habs : |x.2| ≤ delta / 2 := abs_le.mpr hx.2
    have hdist : dist x.2 0 < delta := by
      rw [Real.dist_eq]
      simpa using habs.trans_lt (by linarith : delta / 2 < delta)
    have htest := hdelta hdist
    simpa [normalCoordinateTestGap, Real.dist_eq] using htest.le
  have hinside :
      ‖∫ x in sheetNormalTube (delta / 2),
        normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x ∂volume‖ ≤ eta / 2 :=
    norm_setIntegral_normalCoordinateTestGap_mul_le_on_sheetNormalTube_one
      epsilon (delta / 2) (eta / 2) (by linarith) test hlocal
  have houtside :
      ‖∫ x in (sheetNormalTube (delta / 2))ᶜ,
        normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x ∂volume‖ < eta / 2 := by
    simpa [Real.dist_eq] using hepsilon
  have hsplit :
      (∫ x : ℝ × ℝ,
        normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x ∂volume) =
        (∫ x in sheetNormalTube (delta / 2),
          normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x ∂volume) +
          ∫ x in (sheetNormalTube (delta / 2))ᶜ,
            normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x ∂volume := by
    exact (integral_add_compl (measurableSet_sheetNormalTube (delta / 2))
      (integrable_normalCoordinateTestGap_mul_mixedPosteriorWeight
        epsilon test hcontinuous bound hbound)).symm
  rw [hsplit]
  calc
    dist
        ((∫ x in sheetNormalTube (delta / 2),
          normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x ∂volume) +
          ∫ x in (sheetNormalTube (delta / 2))ᶜ,
            normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x ∂volume) 0 =
        ‖(∫ x in sheetNormalTube (delta / 2),
          normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x ∂volume) +
          ∫ x in (sheetNormalTube (delta / 2))ᶜ,
            normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x ∂volume‖ := by
      rw [Real.dist_eq]
      simp
    _ ≤ ‖∫ x in sheetNormalTube (delta / 2),
          normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x ∂volume‖ +
          ‖∫ x in (sheetNormalTube (delta / 2))ᶜ,
            normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x ∂volume‖ :=
      norm_add_le _ _
    _ < eta := by linarith

/-- The normal-coordinate posterior expectation of every bounded continuous
test converges to the test evaluated at the selected sheet normal coordinate.
Equivalently, the explicit one-dimensional normal-coordinate test
functionals converge to the Dirac functional at zero.  This is deliberately
not stated as an ambient or tangential posterior weak limit. -/
theorem mixedPosteriorWeight_normalCoordinate_test_tendsto
    (test : ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ y : ℝ, ‖test y‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ =>
      ∫ x : ℝ × ℝ, test x.2 * mixedPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 (test 0)) := by
  have hgap := normalCoordinateTestGap_integral_tendsto_zero
    test hcontinuous bound hbound
  have hsum : Tendsto (fun epsilon : ℝ =>
      (∫ x : ℝ × ℝ,
        normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x ∂volume) + test 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 + test 0)) :=
    hgap.add tendsto_const_nhds
  have hidentity : ∀ epsilon : ℝ,
      (∫ x : ℝ × ℝ, test x.2 * mixedPosteriorWeight epsilon x ∂volume) =
        (∫ x : ℝ × ℝ,
          normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x ∂volume) + test 0 := by
    intro epsilon
    have hgap_integrable := integrable_normalCoordinateTestGap_mul_mixedPosteriorWeight
      epsilon test hcontinuous bound hbound
    have hconstant_integrable : Integrable (fun x : ℝ × ℝ =>
        test 0 * mixedPosteriorWeight epsilon x) volume :=
      (integrable_mixedPosteriorWeight epsilon).const_mul (test 0)
    calc
      ∫ x : ℝ × ℝ, test x.2 * mixedPosteriorWeight epsilon x ∂volume =
          ∫ x : ℝ × ℝ,
            (normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x) +
              (test 0 * mixedPosteriorWeight epsilon x) ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        unfold normalCoordinateTestGap
        ring
      _ = (∫ x : ℝ × ℝ,
            normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x ∂volume) +
          ∫ x : ℝ × ℝ, test 0 * mixedPosteriorWeight epsilon x ∂volume :=
        integral_add hgap_integrable hconstant_integrable
      _ = (∫ x : ℝ × ℝ,
            normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x ∂volume) +
          test 0 * ∫ x : ℝ × ℝ, mixedPosteriorWeight epsilon x ∂volume := by
        rw [integral_const_mul]
      _ = (∫ x : ℝ × ℝ,
            normalCoordinateTestGap test x * mixedPosteriorWeight epsilon x ∂volume) + test 0 := by
        rw [integral_mixedPosteriorWeight_eq_one]
        ring
  simpa using Tendsto.congr'
    (Filter.Eventually.of_forall fun epsilon => (hidentity epsilon).symm) hsum

end

end VPSP.P1MixedCodimensionPosteriorLaw

#print axioms VPSP.P1MixedCodimensionPosteriorLaw.mixedEnergy_lower_bound_on_sheetNormalBand
#print axioms VPSP.P1MixedCodimensionPosteriorLaw.ambientLikelihood_le_of_mixedEnergy_lower
#print axioms VPSP.P1MixedCodimensionPosteriorLaw.mixedPosteriorDensity_sheetNormalBand_mass_le
#print axioms VPSP.P1MixedCodimensionPosteriorLaw.mixedPosteriorWeight_sheetNormalBand_mass_le_tail
#print axioms VPSP.P1MixedCodimensionPosteriorLaw.tendsto_inv_mul_exp_neg_inv_sq
#print axioms VPSP.P1MixedCodimensionPosteriorLaw.mixedPosteriorWeight_sheetNormalBand_mass_tendsto_zero
#print axioms VPSP.P1MixedCodimensionPosteriorLaw.sheetNormalTube_compl_subset_band_union_sheetHalfTube_compl
#print axioms VPSP.P1MixedCodimensionPosteriorLaw.mixedPosteriorWeight_setIntegral_union_le
#print axioms VPSP.P1MixedCodimensionPosteriorLaw.mixedPosteriorWeight_sheetNormalTube_compl_mass_tendsto_zero
#print axioms VPSP.P1MixedCodimensionPosteriorLaw.integrable_normalCoordinateTestGap_mul_mixedPosteriorWeight
#print axioms VPSP.P1MixedCodimensionPosteriorLaw.setIntegral_normalCoordinateTestGap_mul_sheetNormalTube_compl_tendsto_zero
#print axioms VPSP.P1MixedCodimensionPosteriorLaw.normalCoordinateTestGap_integral_tendsto_zero
#print axioms VPSP.P1MixedCodimensionPosteriorLaw.mixedPosteriorWeight_normalCoordinate_test_tendsto
