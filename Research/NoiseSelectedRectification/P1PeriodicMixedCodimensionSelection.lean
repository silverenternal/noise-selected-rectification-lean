import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionGaussianTail

/-!
# Actual codimension selection for the periodic mixed witness

The periodic witness has one noncompact codimension-one sheet and a countable
codimension-two isolated family.  The preceding Gaussian-tail module now
proves a real, summable `O(epsilon^2)` bound for that whole isolated family.
This file adds the physically separate sheet-normal barrier and reassembles
the three literal regions (sheet band, isolated union, cemetery) to prove
normal-coordinate posterior concentration onto the sheet.

It deliberately does **not** claim the still-stronger tangential posterior
law on the sheet.  That law requires an independently checked rescaled
one-normal coarea/DCT calculation with its nonconstant `pi / J(s)` weight.
-/

namespace VPSP.P1PeriodicMixedCodimensionSelection

open Filter Topology Set MeasureTheory
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail

noncomputable section

/-- A literal closed normal tube around the codimension-one sheet `y = 0`. -/
def periodicSheetNormalTube (delta : ℝ) : Set (ℝ × ℝ) :=
  Set.univ ×ˢ Icc (-delta) delta

/-- The part of the allocated half-width sheet tube outside a smaller fixed
normal tube.  It is an ambient physical region, not a rescaled proxy. -/
def periodicSheetNormalBand (delta : ℝ) : Set (ℝ × ℝ) :=
  periodicSheetTube \ periodicSheetNormalTube delta

theorem measurableSet_periodicSheetNormalTube (delta : ℝ) :
    MeasurableSet (periodicSheetNormalTube delta) :=
  MeasurableSet.univ.prod measurableSet_Icc

theorem measurableSet_periodicSheetNormalBand (delta : ℝ) :
    MeasurableSet (periodicSheetNormalBand delta) :=
  measurableSet_periodicSheetTube.diff (measurableSet_periodicSheetNormalTube delta)

/-- The full nonlinear periodic residual has a fixed positive energy barrier
on a sheet-normal band.  The `sin(pi*x)` term is retained, while the second
residual coordinate supplies the uniform `1/4` lower factor. -/
theorem periodicMixedEnergy_lower_bound_on_sheetNormalBand
    {delta : ℝ} (hdelta : 0 ≤ delta) {x : ℝ × ℝ}
    (hx : x ∈ periodicSheetNormalBand delta) :
    delta ^ 2 / 4 ≤ periodicMixedEnergy x := by
  have hhalf : |x.2| ≤ 1 / 2 := abs_le.mpr hx.1.2
  have hnot_small : ¬ |x.2| ≤ delta := by
    intro hsmall
    apply hx.2
    constructor
    · exact Set.mem_univ _
    · exact abs_le.mp hsmall
  have hdelta_le_abs : delta ≤ |x.2| := le_of_lt (lt_of_not_ge hnot_small)
  have hsq : delta ^ 2 ≤ x.2 ^ 2 := by
    have habs_sq : delta ^ 2 ≤ |x.2| ^ 2 :=
      (sq_le_sq₀ hdelta (abs_nonneg x.2)).mpr hdelta_le_abs
    simpa [sq_abs] using habs_sq
  have hnormal : x.2 ^ 2 * (Real.sin (Real.pi * x.1) ^ 2 + 1 / 4) ≤
      periodicMixedEnergy x :=
    periodicSheet_energy_lower_bound hhalf
  calc
    delta ^ 2 / 4 = delta ^ 2 * (1 / 4 : ℝ) := by ring
    _ ≤ x.2 ^ 2 * (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right hsq (by norm_num)
    _ ≤ x.2 ^ 2 * (Real.sin (Real.pi * x.1) ^ 2 + 1 / 4) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg x.2)
      nlinarith [sq_nonneg (Real.sin (Real.pi * x.1))]
    _ ≤ periodicMixedEnergy x := hnormal

/-- A genuine energy barrier controls the actual finite-noise likelihood. -/
theorem periodicAmbientLikelihood_le_of_periodicMixedEnergy_lower
    {epsilon a : ℝ} (hepsilon : 0 < epsilon) {x : ℝ × ℝ}
    (henergy : a ≤ periodicMixedEnergy x) :
    periodicAmbientLikelihood epsilon x ≤ Real.exp (-a / (2 * epsilon ^ 2)) := by
  unfold periodicAmbientLikelihood
  apply Real.exp_le_exp.mpr
  have hden : 0 < 2 * epsilon ^ 2 := by positivity
  have hquotient : a / (2 * epsilon ^ 2) ≤
      periodicMixedEnergy x / (2 * epsilon ^ 2) :=
    div_le_div_of_nonneg_right henergy hden.le
  calc
    -(periodicMixedEnergy x) / (2 * epsilon ^ 2) =
        -(periodicMixedEnergy x / (2 * epsilon ^ 2)) := by ring
    _ ≤ -(a / (2 * epsilon ^ 2)) := neg_le_neg hquotient
    _ = -a / (2 * epsilon ^ 2) := by ring

/-- The unnormalized density on a fixed sheet-normal band is suppressed by
the true Gaussian prior mass and the explicit nonlinear energy barrier. -/
theorem periodicPosteriorDensity_sheetNormalBand_mass_le
    {delta epsilon : ℝ} (hdelta : 0 ≤ delta) (hepsilon : 0 < epsilon) :
    ∫ x in periodicSheetNormalBand delta, periodicPosteriorDensity epsilon x ∂volume ≤
      Real.exp (-(delta ^ 2 / 4) / (2 * epsilon ^ 2)) *
        ∫ x : ℝ × ℝ, periodicGaussianPrior x ∂volume := by
  let tail : ℝ := Real.exp (-(delta ^ 2 / 4) / (2 * epsilon ^ 2))
  have hdensity : IntegrableOn (periodicPosteriorDensity epsilon)
      (periodicSheetNormalBand delta) volume :=
    (integrable_periodicPosteriorDensity epsilon).integrableOn
  have hmajorant : IntegrableOn (fun x : ℝ × ℝ => tail * periodicGaussianPrior x)
      (periodicSheetNormalBand delta) volume :=
    (integrable_periodicGaussianPrior.const_mul tail).integrableOn
  have hpointwise : ∀ x ∈ periodicSheetNormalBand delta,
      periodicPosteriorDensity epsilon x ≤ tail * periodicGaussianPrior x := by
    intro x hx
    unfold periodicPosteriorDensity
    calc
      periodicGaussianPrior x * periodicAmbientLikelihood epsilon x ≤
          periodicGaussianPrior x * tail := by
        apply mul_le_mul_of_nonneg_left
          (periodicAmbientLikelihood_le_of_periodicMixedEnergy_lower hepsilon
            (periodicMixedEnergy_lower_bound_on_sheetNormalBand hdelta hx))
          (periodicGaussianPrior_nonneg x)
      _ = tail * periodicGaussianPrior x := by ring
  calc
    ∫ x in periodicSheetNormalBand delta, periodicPosteriorDensity epsilon x ∂volume ≤
        ∫ x in periodicSheetNormalBand delta, tail * periodicGaussianPrior x ∂volume :=
      setIntegral_mono_on hdensity hmajorant (measurableSet_periodicSheetNormalBand delta) hpointwise
    _ = tail * (∫ x in periodicSheetNormalBand delta, periodicGaussianPrior x ∂volume) := by
      rw [integral_const_mul]
    _ ≤ tail * (∫ x : ℝ × ℝ, periodicGaussianPrior x ∂volume) := by
      apply mul_le_mul_of_nonneg_left
      · apply setIntegral_le_integral integrable_periodicGaussianPrior
        exact ae_of_all volume fun x => periodicGaussianPrior_nonneg x
      · exact Real.exp_nonneg _
    _ = Real.exp (-(delta ^ 2 / 4) / (2 * epsilon ^ 2)) *
          ∫ x : ℝ × ℝ, periodicGaussianPrior x ∂volume := by rfl

/-- The elementary normalized sheet-band scale tends to zero. -/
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

/-- After division by the actual sheet evidence, every fixed positive-width
sheet-normal band has vanishing posterior mass. -/
theorem periodicPosteriorWeight_sheetNormalBand_mass_tendsto_zero
    {delta : ℝ} (hdelta : 0 < delta) :
    Tendsto (fun epsilon : ℝ =>
      ∫ x in periodicSheetNormalBand delta, periodicPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ ∫ x in periodicSheetNormalBand delta,
        periodicPosteriorWeight epsilon x ∂volume := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact integral_nonneg fun x => periodicPosteriorWeight_nonneg epsilon x
  have hupper : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x in periodicSheetNormalBand delta,
        periodicPosteriorWeight epsilon x ∂volume) ≤
        ((∫ x : ℝ × ℝ, periodicGaussianPrior x ∂volume) /
          (2 * Real.exp (-(15 / 8 : ℝ)))) *
          (epsilon⁻¹ * Real.exp (-(delta ^ 2 / 8 : ℝ) * epsilon⁻¹ ^ 2)) := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
      with epsilon hepsilon
    have hepsilon_pos : 0 < epsilon := hepsilon.1
    have hmass := periodicPosteriorDensity_sheetNormalBand_mass_le hdelta.le hepsilon_pos
    have hevidence := periodicEvidence_lower_linear hepsilon_pos hepsilon.2
    have hevidence_pos : 0 < periodicEvidence epsilon := periodicEvidence_pos epsilon
    have hprior_nonneg : 0 ≤ ∫ x : ℝ × ℝ, periodicGaussianPrior x ∂volume :=
      integral_nonneg fun x => periodicGaussianPrior_nonneg x
    have htail_nonneg : 0 ≤ Real.exp (-(delta ^ 2 / 4) / (2 * epsilon ^ 2)) :=
      Real.exp_nonneg _
    have htail_eq : Real.exp (-(delta ^ 2 / 4) / (2 * epsilon ^ 2)) =
        Real.exp (-(delta ^ 2 / 8 : ℝ) * epsilon⁻¹ ^ 2) := by
      congr 1
      field_simp [ne_of_gt hepsilon_pos]
      ring
    calc
      (∫ x in periodicSheetNormalBand delta,
          periodicPosteriorWeight epsilon x ∂volume) =
          (∫ x in periodicSheetNormalBand delta,
            periodicPosteriorDensity epsilon x ∂volume) / periodicEvidence epsilon := by
        unfold periodicPosteriorWeight
        rw [integral_div]
      _ ≤ (Real.exp (-(delta ^ 2 / 4) / (2 * epsilon ^ 2)) *
          ∫ x : ℝ × ℝ, periodicGaussianPrior x ∂volume) / periodicEvidence epsilon :=
        div_le_div_of_nonneg_right hmass hevidence_pos.le
      _ ≤ (Real.exp (-(delta ^ 2 / 4) / (2 * epsilon ^ 2)) *
          ∫ x : ℝ × ℝ, periodicGaussianPrior x ∂volume) /
          (2 * epsilon * Real.exp (-(15 / 8 : ℝ))) :=
        div_le_div_of_nonneg_left (mul_nonneg htail_nonneg hprior_nonneg) (by positivity) hevidence
      _ = ((∫ x : ℝ × ℝ, periodicGaussianPrior x ∂volume) /
          (2 * Real.exp (-(15 / 8 : ℝ)))) *
          (epsilon⁻¹ * Real.exp (-(delta ^ 2 / 8 : ℝ) * epsilon⁻¹ ^ 2)) := by
        rw [htail_eq]
        field_simp [ne_of_gt hepsilon_pos, ne_of_gt (Real.exp_pos (-(15 / 8 : ℝ)))]
  have hscale := tendsto_inv_mul_exp_neg_inv_sq
    (show 0 < delta ^ 2 / 8 by positivity : 0 < (delta ^ 2 / 8 : ℝ))
  have hlimit : Tendsto (fun epsilon : ℝ =>
      ((∫ x : ℝ × ℝ, periodicGaussianPrior x ∂volume) /
        (2 * Real.exp (-(15 / 8 : ℝ)))) *
        (epsilon⁻¹ * Real.exp (-(delta ^ 2 / 8 : ℝ) * epsilon⁻¹ ^ 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hscale.const_mul
      ((∫ x : ℝ × ℝ, periodicGaussianPrior x ∂volume) /
        (2 * Real.exp (-(15 / 8 : ℝ))))
  exact squeeze_zero' hnonneg hupper hlimit

/-- The complement of the allocated sheet tube is exactly controlled by the
two other physical regions: the countable isolated union and the cemetery.
No branch density is duplicated in this reassembly. -/
theorem periodicSheetTube_compl_subset_isolatedUnion_cemetery :
    periodicSheetTubeᶜ ⊆
      (⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex i)) ∪ periodicTubeCemetery 0 := by
  intro x hxsheet
  by_cases hisolated : x ∈ ⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex i)
  · exact Or.inl hisolated
  · right
    unfold periodicTubeCemetery
    intro hallocated
    rcases Set.mem_iUnion.mp hallocated with ⟨i, hi⟩
    cases i with
    | zero => exact hxsheet hi
    | succ i =>
        apply hisolated
        exact Set.mem_iUnion.mpr ⟨i, hi⟩

/-- A reusable, overlap-safe union bound for the normalized periodic
posterior.  The second set is first reduced by the first before additivity is
used, so this lemma never double-counts shared boundaries. -/
theorem periodicPosteriorWeight_setIntegral_union_le
    (epsilon : ℝ) (s t : Set (ℝ × ℝ))
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ∫ x in s ∪ t, periodicPosteriorWeight epsilon x ∂volume ≤
      (∫ x in s, periodicPosteriorWeight epsilon x ∂volume) +
        ∫ x in t, periodicPosteriorWeight epsilon x ∂volume := by
  let density : ℝ × ℝ → ℝ := periodicPosteriorWeight epsilon
  have hdensity : Integrable density volume := integrable_periodicPosteriorWeight epsilon
  have hnonneg : ∀ x, 0 ≤ density x := fun x => periodicPosteriorWeight_nonneg epsilon x
  have hset_eq : s ∪ t = s ∪ (t \ s) := by
    ext x
    simp
  calc
    ∫ x in s ∪ t, periodicPosteriorWeight epsilon x ∂volume =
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
    _ = (∫ x in s, periodicPosteriorWeight epsilon x ∂volume) +
          ∫ x in t, periodicPosteriorWeight epsilon x ∂volume := by rfl

/-- The normalized posterior gives vanishing mass to the literal complement
of the allocated codimension-one sheet tube. -/
theorem periodicPosteriorWeight_sheetTube_compl_mass_tendsto_zero :
    Tendsto (fun epsilon : ℝ =>
      ∫ x in periodicSheetTubeᶜ, periodicPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ ∫ x in periodicSheetTubeᶜ, periodicPosteriorWeight epsilon x ∂volume := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact integral_nonneg fun x => periodicPosteriorWeight_nonneg epsilon x
  have hupper : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x in periodicSheetTubeᶜ, periodicPosteriorWeight epsilon x ∂volume) ≤
        (∫ x in (⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex i)),
          periodicPosteriorWeight epsilon x ∂volume) +
          ∫ x in periodicTubeCemetery epsilon, periodicPosteriorWeight epsilon x ∂volume := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    calc
      ∫ x in periodicSheetTubeᶜ, periodicPosteriorWeight epsilon x ∂volume ≤
          ∫ x in (⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex i)) ∪
            periodicTubeCemetery epsilon, periodicPosteriorWeight epsilon x ∂volume := by
        apply setIntegral_mono_set (integrable_periodicPosteriorWeight epsilon).integrableOn
        · exact Filter.Eventually.of_forall fun x => periodicPosteriorWeight_nonneg epsilon x
        · exact Filter.Eventually.of_forall fun x hx =>
            periodicSheetTube_compl_subset_isolatedUnion_cemetery hx
      _ ≤ (∫ x in (⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex i)),
            periodicPosteriorWeight epsilon x ∂volume) +
            ∫ x in periodicTubeCemetery epsilon, periodicPosteriorWeight epsilon x ∂volume :=
        periodicPosteriorWeight_setIntegral_union_le epsilon
          (⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex i))
          (periodicTubeCemetery epsilon)
          (MeasurableSet.iUnion fun i => measurableSet_periodicIsolatedTube _)
          (by
            unfold periodicTubeCemetery
            exact (MeasurableSet.iUnion fun i => measurableSet_periodicTubeCell 0 i).compl)
  have hlimit : Tendsto (fun epsilon : ℝ =>
      (∫ x in (⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex i)),
        periodicPosteriorWeight epsilon x ∂volume) +
        ∫ x in periodicTubeCemetery epsilon, periodicPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using periodicPosteriorWeight_iUnion_isolatedTubes_mass_tendsto_zero.add
      periodicPosteriorWeight_cemetery_mass_tendsto_zero
  exact squeeze_zero' hnonneg hupper hlimit

/-- A point outside a smaller normal tube is either in the fixed physical
sheet band or outside the allocated sheet tube entirely. -/
theorem periodicSheetNormalTube_compl_subset_band_union_sheetTube_compl
    (delta : ℝ) :
    (periodicSheetNormalTube delta)ᶜ ⊆ periodicSheetNormalBand delta ∪ periodicSheetTubeᶜ := by
  intro x hx
  by_cases hsheet : x ∈ periodicSheetTube
  · left
    exact ⟨hsheet, hx⟩
  · right
    exact hsheet

/-- **Actual periodic codimension selection.** For every fixed positive
normal width, the complete normalized posterior eventually lies in that
width around `y = 0`; the countable codimension-two family and the physical
cemetery do not retain posterior mass. -/
theorem periodicPosteriorWeight_sheetNormalTube_compl_mass_tendsto_zero
    {delta : ℝ} (hdelta : 0 < delta) :
    Tendsto (fun epsilon : ℝ =>
      ∫ x in (periodicSheetNormalTube delta)ᶜ,
        periodicPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ ∫ x in (periodicSheetNormalTube delta)ᶜ,
        periodicPosteriorWeight epsilon x ∂volume := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact integral_nonneg fun x => periodicPosteriorWeight_nonneg epsilon x
  have hupper : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x in (periodicSheetNormalTube delta)ᶜ,
        periodicPosteriorWeight epsilon x ∂volume) ≤
        (∫ x in periodicSheetNormalBand delta,
          periodicPosteriorWeight epsilon x ∂volume) +
          ∫ x in periodicSheetTubeᶜ, periodicPosteriorWeight epsilon x ∂volume := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    calc
      ∫ x in (periodicSheetNormalTube delta)ᶜ,
          periodicPosteriorWeight epsilon x ∂volume ≤
          ∫ x in periodicSheetNormalBand delta ∪ periodicSheetTubeᶜ,
            periodicPosteriorWeight epsilon x ∂volume := by
        apply setIntegral_mono_set (integrable_periodicPosteriorWeight epsilon).integrableOn
        · exact Filter.Eventually.of_forall fun x => periodicPosteriorWeight_nonneg epsilon x
        · exact Filter.Eventually.of_forall fun x hx =>
            periodicSheetNormalTube_compl_subset_band_union_sheetTube_compl delta hx
      _ ≤ (∫ x in periodicSheetNormalBand delta,
            periodicPosteriorWeight epsilon x ∂volume) +
            ∫ x in periodicSheetTubeᶜ, periodicPosteriorWeight epsilon x ∂volume :=
        periodicPosteriorWeight_setIntegral_union_le epsilon
          (periodicSheetNormalBand delta) periodicSheetTubeᶜ
          (measurableSet_periodicSheetNormalBand delta)
          measurableSet_periodicSheetTube.compl
  have hlimit : Tendsto (fun epsilon : ℝ =>
      (∫ x in periodicSheetNormalBand delta,
        periodicPosteriorWeight epsilon x ∂volume) +
        ∫ x in periodicSheetTubeᶜ, periodicPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (periodicPosteriorWeight_sheetNormalBand_mass_tendsto_zero hdelta).add
      periodicPosteriorWeight_sheetTube_compl_mass_tendsto_zero
  exact squeeze_zero' hnonneg hupper hlimit

end

#print axioms VPSP.P1PeriodicMixedCodimensionSelection.periodicMixedEnergy_lower_bound_on_sheetNormalBand
#print axioms VPSP.P1PeriodicMixedCodimensionSelection.periodicPosteriorWeight_sheetNormalBand_mass_tendsto_zero
#print axioms VPSP.P1PeriodicMixedCodimensionSelection.periodicPosteriorWeight_sheetTube_compl_mass_tendsto_zero
#print axioms VPSP.P1PeriodicMixedCodimensionSelection.periodicPosteriorWeight_sheetNormalTube_compl_mass_tendsto_zero
