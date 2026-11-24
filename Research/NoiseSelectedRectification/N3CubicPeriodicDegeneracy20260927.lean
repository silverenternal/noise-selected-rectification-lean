import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionGaussianTail

/-! A genuinely different periodic map whose countable isolated zeros are
transversally cubic. The local likelihood has the scale ε^(4/3), exposing the
need for full-rank isolated charts in any uniform ε² theorem. -/

namespace VPSP.N3CubicPeriodicDegeneracy20260927

open Set MeasureTheory Filter Topology
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionGaussianTail

noncomputable section

def cubicPeriodicForward (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2 * Real.sin (Real.pi * z.1) ^ 3, z.2 * (z.2 - 1))

def cubicPeriodicEnergy (z : ℝ × ℝ) : ℝ :=
  (cubicPeriodicForward z).1 ^ 2 + (cubicPeriodicForward z).2 ^ 2

theorem cubicPeriodicForward_eq_zero_iff (z : ℝ × ℝ) :
    cubicPeriodicForward z = (0, 0) ↔
      z.2 = 0 ∨ ∃ n : ℤ, z = periodicIsolatedPoint n := by
  constructor
  · intro hz
    have hfirst : z.2 * Real.sin (Real.pi * z.1) ^ 3 = 0 := by
      simpa [cubicPeriodicForward] using congrArg Prod.fst hz
    have hsecond : z.2 * (z.2 - 1) = 0 := by
      simpa [cubicPeriodicForward] using congrArg Prod.snd hz
    rcases mul_eq_zero.mp hsecond with hy | hy
    · exact Or.inl hy
    · right
      have hyone : z.2 = 1 := sub_eq_zero.mp hy
      have hsin : Real.sin (Real.pi * z.1) = 0 := by
        rcases mul_eq_zero.mp hfirst with hzero | hsin
        · linarith
        · by_contra hne
          exact (pow_ne_zero 3 hne) hsin
      rcases Real.sin_eq_zero_iff.mp hsin with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      apply Prod.ext
      · dsimp [periodicIsolatedPoint]
        have hphase : Real.pi * z.1 = (n : ℝ) * Real.pi := hn.symm
        nlinarith [Real.pi_pos]
      · simpa [periodicIsolatedPoint] using hyone
  · rintro (hy | ⟨n, rfl⟩)
    · simp [cubicPeriodicForward, hy]
    · have hs : Real.sin (Real.pi * (n : ℝ)) = 0 := by
        rw [mul_comm]
        exact Real.sin_int_mul_pi n
      simp [cubicPeriodicForward, periodicIsolatedPoint, hs]

/-- Along an isolated branch, the horizontal derivative is exactly zero. -/
theorem cubicHorizontal_hasDerivAt_zero (n : ℤ) :
    HasDerivAt (fun x : ℝ => Real.sin (Real.pi * x) ^ 3) 0 (n : ℝ) := by
  have hsin : Real.sin (Real.pi * (n : ℝ)) = 0 := by
    rw [mul_comm]
    exact Real.sin_int_mul_pi n
  change HasDerivAt ((fun x : ℝ => Real.sin (Real.pi * x)) ^ 3) 0 (n : ℝ)
  simpa [hsin] using
    (((hasDerivAt_id (n : ℝ)).const_mul Real.pi).sin.pow 3)

def cubicBox (t : ℝ) : Set (ℝ × ℝ) :=
  Icc (-t) t ×ˢ Icc (1 - t ^ 3) (1 + t ^ 3)

theorem cubicBox_disjoint_sheet {t : ℝ} (ht : 0 < t) (htsmall : t ≤ 1 / 4) :
    Disjoint (cubicBox t) VPSP.P1PeriodicMixedCodimensionPhysicalAllocation.periodicSheetTube := by
  apply Set.disjoint_left.mpr
  intro z hzbox hzsheet
  have ht3 : t ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ ht.le htsmall 3
  have hybox : 1 - t ^ 3 ≤ z.2 := hzbox.2.1
  have hysheet : z.2 ≤ 1 / 2 := hzsheet.2.2
  norm_num at ht3
  linarith

theorem cubicEnergy_box_bound {t : ℝ} (ht : 0 < t) (htsmall : t ≤ 1 / 4)
    {z : ℝ × ℝ} (hz : z ∈ cubicBox t) :
    cubicPeriodicEnergy z ≤ 17000 * t ^ 6 := by
  obtain ⟨hx, hy⟩ := hz
  have hxabs : |z.1| ≤ t := abs_le.mpr ⟨by simpa using hx.1, hx.2⟩
  have hsin : |Real.sin (Real.pi * z.1)| ≤ 4 * t := by
    calc
      |Real.sin (Real.pi * z.1)| ≤ |Real.pi * z.1| := Real.abs_sin_le_abs
      _ = Real.pi * |z.1| := by rw [abs_mul, abs_of_pos Real.pi_pos]
      _ ≤ 4 * t := by nlinarith [Real.pi_le_four, abs_nonneg z.1]
  have ht3 : t ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ ht.le htsmall 3
  have hylo : 0 ≤ z.2 := by nlinarith [hy.1]
  have hyhi : z.2 ≤ 2 := by nlinarith [hy.2]
  have hdy : |z.2 - 1| ≤ t ^ 3 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsin3 : |Real.sin (Real.pi * z.1) ^ 3| ≤ (4 * t) ^ 3 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 3
  have hfirst : |z.2 * Real.sin (Real.pi * z.1) ^ 3| ≤ 128 * t ^ 3 := by
    rw [abs_mul, abs_of_nonneg hylo]
    nlinarith [mul_nonneg (by positivity : 0 ≤ 2 - z.2)
      (by positivity : 0 ≤ |Real.sin (Real.pi * z.1) ^ 3|)]
  have hsecond : |z.2 * (z.2 - 1)| ≤ 2 * t ^ 3 := by
    rw [abs_mul, abs_of_nonneg hylo]
    nlinarith [mul_nonneg (by positivity : 0 ≤ 2 - z.2)
      (by positivity : 0 ≤ |z.2 - 1|)]
  unfold cubicPeriodicEnergy cubicPeriodicForward
  have hfirstsq := sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 128 * t ^ 3) |>.mpr hfirst
  have hsecondsq := sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2 * t ^ 3) |>.mpr hsecond
  nlinarith [sq_abs (z.2 * Real.sin (Real.pi * z.1) ^ 3),
    sq_abs (z.2 * (z.2 - 1)), sq_nonneg (t ^ 3)]

def cubicPosteriorDensity (epsilon : ℝ) (z : ℝ × ℝ) : ℝ :=
  periodicGaussianPrior z * Real.exp (-(cubicPeriodicEnergy z) / (2 * epsilon ^ 2))

def cubicEvidence (epsilon : ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, cubicPosteriorDensity epsilon z ∂volume

def cubicBoxMass (t : ℝ) : ℝ :=
  ∫ z in cubicBox t, cubicPosteriorDensity (t ^ 3) z ∂volume

theorem cubicEnergy_nonneg (z : ℝ × ℝ) : 0 ≤ cubicPeriodicEnergy z := by
  unfold cubicPeriodicEnergy
  positivity

theorem cubicPosteriorDensity_nonneg (epsilon : ℝ) (z : ℝ × ℝ) :
    0 ≤ cubicPosteriorDensity epsilon z := by
  unfold cubicPosteriorDensity
  exact mul_nonneg (periodicGaussianPrior_nonneg z) (Real.exp_nonneg _)

theorem continuous_cubicPosteriorDensity (epsilon : ℝ) :
    Continuous (cubicPosteriorDensity epsilon) := by
  unfold cubicPosteriorDensity periodicGaussianPrior cubicPeriodicEnergy cubicPeriodicForward
  fun_prop

theorem integrable_cubicPosteriorDensity (epsilon : ℝ) :
    Integrable (cubicPosteriorDensity epsilon) volume := by
  refine integrable_periodicGaussianPrior.mono'
    (continuous_cubicPosteriorDensity epsilon).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (cubicPosteriorDensity_nonneg epsilon z)]
  unfold cubicPosteriorDensity
  apply mul_le_of_le_one_right (periodicGaussianPrior_nonneg z)
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (cubicEnergy_nonneg z)) (by positivity)

theorem cubicPosteriorDensity_box_lower {t : ℝ} (ht : 0 < t)
    (htsmall : t ≤ 1 / 4) {z : ℝ × ℝ} (hz : z ∈ cubicBox t) :
    Real.exp (-8503) ≤ cubicPosteriorDensity (t ^ 3) z := by
  have henergy := cubicEnergy_box_bound ht htsmall hz
  obtain ⟨hx, hy⟩ := hz
  have hxabs : |z.1| ≤ t := abs_le.mpr ⟨by simpa using hx.1, hx.2⟩
  have ht3 : t ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ ht.le htsmall 3
  have hylo : 0 ≤ z.2 := by nlinarith [hy.1]
  have hyhi : z.2 ≤ 2 := by nlinarith [hy.2]
  have hx2 : z.1 ^ 2 ≤ 1 := by
    have h := sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      |>.mpr (le_trans (le_trans hxabs htsmall) (by norm_num : (1 / 4 : ℝ) ≤ 1))
    nlinarith [sq_abs z.1]
  have hy2 : z.2 ^ 2 ≤ 4 := by nlinarith
  have hprior : Real.exp (-3) ≤ periodicGaussianPrior z := by
    unfold periodicGaussianPrior
    apply Real.exp_le_exp.mpr
    nlinarith
  have hlikelihood : Real.exp (-8500) ≤
      Real.exp (-(cubicPeriodicEnergy z) / (2 * (t ^ 3) ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have ht6 : 0 < t ^ 6 := by positivity
    have hden : 0 < 2 * (t ^ 3) ^ 2 := by positivity
    have hbound : cubicPeriodicEnergy z / (2 * (t ^ 3) ^ 2) ≤ 8500 := by
      apply (div_le_iff₀ hden).mpr
      nlinarith [henergy]
    simpa only [neg_div] using (neg_le_neg hbound)
  unfold cubicPosteriorDensity
  calc
    Real.exp (-8503) = Real.exp (-3) * Real.exp (-8500) := by
      rw [← Real.exp_add]
      ring
    _ ≤ periodicGaussianPrior z *
          Real.exp (-(cubicPeriodicEnergy z) / (2 * (t ^ 3) ^ 2)) :=
      mul_le_mul hprior hlikelihood (Real.exp_nonneg _) (periodicGaussianPrior_nonneg z)

theorem cubicEvidence_lower_fourthPower {t : ℝ} (ht : 0 < t)
    (htsmall : t ≤ 1 / 4) :
    4 * t ^ 4 * Real.exp (-8503) ≤ cubicEvidence (t ^ 3) := by
  let box : Set (ℝ × ℝ) := cubicBox t
  let lower : ℝ := Real.exp (-8503)
  have hbox : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
  have hcompact : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hconstant_integrable : IntegrableOn (fun _ : ℝ × ℝ => lower) box volume :=
    continuous_const.continuousOn.integrableOn_compact hcompact
  have hdensity_integrable : IntegrableOn (cubicPosteriorDensity (t ^ 3)) box volume :=
    (integrable_cubicPosteriorDensity (t ^ 3)).integrableOn
  have hbox_lower :
      (∫ z in box, lower ∂volume) ≤
        ∫ z in box, cubicPosteriorDensity (t ^ 3) z ∂volume := by
    apply setIntegral_mono_on hconstant_integrable hdensity_integrable hbox
    intro z hz
    exact cubicPosteriorDensity_box_lower ht htsmall hz
  have hbox_full :
      (∫ z in box, cubicPosteriorDensity (t ^ 3) z ∂volume) ≤
        cubicEvidence (t ^ 3) := by
    unfold cubicEvidence
    apply setIntegral_le_integral (integrable_cubicPosteriorDensity (t ^ 3))
    exact ae_of_all volume fun z => cubicPosteriorDensity_nonneg (t ^ 3) z
  have hbox_volume : (volume.restrict box).real Set.univ = 4 * t ^ 4 := by
    rw [Measure.real, Measure.restrict_apply_univ box]
    dsimp [box, cubicBox]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    norm_num
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ t + t),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ t ^ 3 + t ^ 3)]
    ring
  have hconstant_mass : (∫ z in box, lower ∂volume) = 4 * t ^ 4 * lower := by
    rw [MeasureTheory.integral_const, hbox_volume]
    simp [smul_eq_mul]
  calc
    4 * t ^ 4 * Real.exp (-8503) = ∫ z in box, lower ∂volume := by
      simpa [lower] using hconstant_mass.symm
    _ ≤ ∫ z in box, cubicPosteriorDensity (t ^ 3) z ∂volume := hbox_lower
    _ ≤ cubicEvidence (t ^ 3) := hbox_full

/-- The actual mass of a single isolated-root box has cubic transverse
scaling. The box stays above the sheet for `t ≤ 1/4`. -/
theorem cubicBoxMass_lower_fourthPower {t : ℝ} (ht : 0 < t)
    (htsmall : t ≤ 1 / 4) :
    4 * t ^ 4 * Real.exp (-8503) ≤ cubicBoxMass t := by
  let box : Set (ℝ × ℝ) := cubicBox t
  let lower : ℝ := Real.exp (-8503)
  have hbox : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
  have hcompact : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hconstant_integrable : IntegrableOn (fun _ : ℝ × ℝ => lower) box volume :=
    continuous_const.continuousOn.integrableOn_compact hcompact
  have hdensity_integrable : IntegrableOn (cubicPosteriorDensity (t ^ 3)) box volume :=
    (integrable_cubicPosteriorDensity (t ^ 3)).integrableOn
  have hbox_lower :
      (∫ z in box, lower ∂volume) ≤
        ∫ z in box, cubicPosteriorDensity (t ^ 3) z ∂volume := by
    apply setIntegral_mono_on hconstant_integrable hdensity_integrable hbox
    intro z hz
    exact cubicPosteriorDensity_box_lower ht htsmall hz
  have hbox_volume : (volume.restrict box).real Set.univ = 4 * t ^ 4 := by
    rw [Measure.real, Measure.restrict_apply_univ box]
    dsimp [box, cubicBox]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    norm_num
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ t + t),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ t ^ 3 + t ^ 3)]
    ring
  have hconstant_mass : (∫ z in box, lower ∂volume) = 4 * t ^ 4 * lower := by
    rw [MeasureTheory.integral_const, hbox_volume]
    simp [smul_eq_mul]
  exact (by simpa only [cubicBoxMass, lower, box] using
    (hconstant_mass.symm.trans_le hbox_lower))

/-- The single isolated-root Gaussian mass cannot obey an order-ε² bound:
for ε=t³, its ε²-rescaled mass tends to infinity. -/
theorem cubicBoxMass_over_epsilon_sq_tendsto_atTop :
    Tendsto (fun t : ℝ => cubicBoxMass t / (t ^ 3) ^ 2)
      (𝓝[>] (0 : ℝ)) atTop := by
  have hdiv : Tendsto
      (fun t : ℝ => (t⁻¹) ^ 2 * (4 * Real.exp (-8503)))
      (𝓝[>] (0 : ℝ)) atTop := by
    exact ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
      tendsto_inv_nhdsGT_zero).atTop_mul_const (by positivity)
  apply tendsto_atTop_mono' _ ?_ hdiv
  filter_upwards [self_mem_nhdsWithin,
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4)).filter_mono
      nhdsWithin_le_nhds] with t ht htsmall
  have htpos : 0 < t := ht
  have hmass := cubicBoxMass_lower_fourthPower htpos htsmall
  have hden : 0 < (t ^ 3) ^ 2 := by positivity
  have hquotient : 4 * t ^ 4 * Real.exp (-8503) / (t ^ 3) ^ 2 ≤
      cubicBoxMass t / (t ^ 3) ^ 2 :=
    div_le_div_of_nonneg_right hmass hden.le
  have hidentity : (t⁻¹) ^ 2 * (4 * Real.exp (-8503)) =
      4 * t ^ 4 * Real.exp (-8503) / (t ^ 3) ^ 2 := by
    field_simp [ne_of_gt htpos]
  simpa only [hidentity] using hquotient

end
end VPSP.N3CubicPeriodicDegeneracy20260927

#print axioms VPSP.N3CubicPeriodicDegeneracy20260927.cubicPeriodicForward_eq_zero_iff
#print axioms VPSP.N3CubicPeriodicDegeneracy20260927.cubicHorizontal_hasDerivAt_zero
#print axioms VPSP.N3CubicPeriodicDegeneracy20260927.cubicBoxMass_over_epsilon_sq_tendsto_atTop
