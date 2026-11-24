import Research.NoiseSelectedRectification.N2ProfileClassFGeometry20260927
import Research.NoiseSelectedRectification.P1TwoNormalGaussianMass
import Research.NoiseSelectedRectification.P2NSRSGaussianDensityPrior
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-! Per-root rescaling atoms for a periodic simple-root profile. -/

namespace VPSP.N2ProfileClassIsolatedAtoms20260927

open Filter Topology MeasureTheory Set
open VPSP.P1PeriodicCleanFibreClass
open VPSP.P1PeriodicCleanFibreClass.PeriodicSimpleRootProfile
open VPSP.P1TwoNormalGaussianMass

noncomputable section

/-- The removable quotient `g(a+εu)/ε` written through its continuous
divided difference. This keeps the physical root slope visible. -/
def scaledRootResidual (profile : PeriodicSimpleRootProfile)
    (a ε u : ℝ) : ℝ :=
  u * dslope profile.g a (a + ε * u)

theorem scaledRootResidual_identity (profile : PeriodicSimpleRootProfile)
    {a ε u : ℝ} (ha : profile.g a = 0) :
    ε * scaledRootResidual profile a ε u = profile.g (a + ε * u) := by
  have h := sub_smul_dslope profile.g a (a + ε * u)
  simpa [scaledRootResidual, ha, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm]
    using h

theorem scaledRootResidual_tendsto (profile : PeriodicSimpleRootProfile)
    (a u : ℝ) :
    Tendsto (fun ε : ℝ => scaledRootResidual profile a ε u)
      (𝓝 (0 : ℝ)) (𝓝 (u * deriv profile.g a)) := by
  have hdiff : DifferentiableAt ℝ profile.g a :=
    profile.contDiff_three.differentiable (by norm_num) a
  have hslope : ContinuousAt (dslope profile.g a) a :=
    continuousAt_dslope_same.mpr hdiff
  have harg : Tendsto (fun ε : ℝ => a + ε * u) (𝓝 (0 : ℝ)) (𝓝 a) := by
    have hc : ContinuousAt (fun ε : ℝ => a + ε * u) 0 := by fun_prop
    simpa using hc.tendsto
  have h : Tendsto (fun ε : ℝ => u * dslope profile.g a (a + ε * u))
      (𝓝 (0 : ℝ)) (𝓝 (u * deriv profile.g a)) := by
    simpa [dslope_same] using
      (tendsto_const_nhds.mul (hslope.tendsto.comp harg))
  exact h

/-- Genuine rescaled two-dimensional likelihood kernel including the
unnormalized Gaussian prior. -/
def isolatedScaledKernel (profile : PeriodicSimpleRootProfile)
    (a ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-((a + ε * p.1) ^ 2 + (1 + ε * p.2) ^ 2) / 2) *
    Real.exp (-((1 + ε * p.2) ^ 2 *
      (scaledRootResidual profile a ε p.1 ^ 2 + p.2 ^ 2)) / 2)

def isolatedLimitKernel (profile : PeriodicSimpleRootProfile)
    (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(a ^ 2 + 1) / 2) *
    Real.exp (-((p.1 * deriv profile.g a) ^ 2 + p.2 ^ 2) / 2)

theorem isolatedScaledKernel_tendsto (profile : PeriodicSimpleRootProfile)
    (a : ℝ) (p : ℝ × ℝ) :
    Tendsto (fun ε : ℝ => isolatedScaledKernel profile a ε p)
      (𝓝[>] (0 : ℝ)) (𝓝 (isolatedLimitKernel profile a p)) := by
  have hr := (scaledRootResidual_tendsto profile a p.1).mono_left
    (inf_le_left : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  have hprior : ContinuousAt
      (fun ε : ℝ => Real.exp (-((a + ε * p.1) ^ 2 + (1 + ε * p.2) ^ 2) / 2)) 0 := by
    fun_prop
  have hlik : Tendsto (fun ε : ℝ => Real.exp (-((1 + ε * p.2) ^ 2 *
      (scaledRootResidual profile a ε p.1 ^ 2 + p.2 ^ 2)) / 2))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp (-((p.1 * deriv profile.g a) ^ 2 + p.2 ^ 2) / 2))) := by
    have hlin : Tendsto (fun ε : ℝ => 1 + ε * p.2)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : ContinuousAt (fun ε : ℝ => 1 + ε * p.2) 0 := by fun_prop
      simpa [nhdsWithin] using hc.tendsto.mono_left
        (inf_le_left : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    have hconst : Tendsto (fun _ : ℝ => p.2 ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (p.2 ^ 2)) := tendsto_const_nhds
    have hcore : Tendsto (fun ε : ℝ => (1 + ε * p.2) ^ 2 *
        (scaledRootResidual profile a ε p.1 ^ 2 + p.2 ^ 2))
        (𝓝[>] (0 : ℝ))
        (𝓝 (((p.1 * deriv profile.g a) ^ 2 + p.2 ^ 2))) := by
      simpa using (hlin.pow 2).mul ((hr.pow 2).add hconst)
    have hneg := hcore.neg.div_const 2
    convert Real.continuous_exp.continuousAt.tendsto.comp hneg using 1
    simp only [Function.comp_def]
  have h := (hprior.tendsto.mono_left
    (inf_le_left : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))).mul hlik
  simpa [nhdsWithin, isolatedScaledKernel, isolatedLimitKernel] using h

theorem isolatedScaled_energy_identity (profile : PeriodicSimpleRootProfile)
    {a ε : ℝ} (ha : profile.g a = 0) (p : ℝ × ℝ) :
    profile.energy (isolatedTubeCoordinate a (ε * p.1) (ε * p.2)) =
      ε ^ 2 * ((1 + ε * p.2) ^ 2 *
        (scaledRootResidual profile a ε p.1 ^ 2 + p.2 ^ 2)) := by
  rw [profile.energy_at_isolated,
    ← scaledRootResidual_identity profile (a := a) (ε := ε) (u := p.1) ha]
  ring

/-- Uniform finite-noise normal Gaussian envelope on a physical root cell;
the only remaining index dependence is the prior at the root centre. -/
theorem isolatedScaledKernel_le_majorant
    (profile : PeriodicSimpleRootProfile) {a ε δ c : ℝ}
    (ha : profile.g a = 0) (hε : 0 < ε) (hδ : 0 < δ)
    (henergy : ∀ u v : ℝ, |u| < δ → |v| < δ →
      (1 - δ) ^ 2 * (c ^ 2 * u ^ 2 + v ^ 2) ≤
        profile.energy (isolatedTubeCoordinate a u v))
    {p : ℝ × ℝ} (hu : |ε * p.1| < δ) (hv : |ε * p.2| < δ) :
    isolatedScaledKernel profile a ε p ≤
      Real.exp (δ ^ 2 / 2 - a ^ 2 / 4) *
        Real.exp (-((1 - δ) ^ 2 * (c ^ 2 * p.1 ^ 2 + p.2 ^ 2)) / 2) := by
  have ht : (ε * p.1) ^ 2 ≤ δ ^ 2 := by
    have := (abs_lt.mp hu)
    nlinarith [sq_nonneg (ε * p.1 + δ), sq_nonneg (ε * p.1 - δ)]
  have hprior : -((a + ε * p.1) ^ 2 + (1 + ε * p.2) ^ 2) / 2 ≤
      δ ^ 2 / 2 - a ^ 2 / 4 := by
    nlinarith [sq_nonneg (a + 2 * ε * p.1), sq_nonneg (1 + ε * p.2)]
  have hnormal := henergy (ε * p.1) (ε * p.2) hu hv
  rw [isolatedScaled_energy_identity profile ha p] at hnormal
  have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hnormalized : (1 - δ) ^ 2 * (c ^ 2 * p.1 ^ 2 + p.2 ^ 2) ≤
      (1 + ε * p.2) ^ 2 *
        (scaledRootResidual profile a ε p.1 ^ 2 + p.2 ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hnormal (inv_nonneg.mpr hεsq.le)]
  have hlikelihood : -((1 + ε * p.2) ^ 2 *
      (scaledRootResidual profile a ε p.1 ^ 2 + p.2 ^ 2)) / 2 ≤
      -((1 - δ) ^ 2 * (c ^ 2 * p.1 ^ 2 + p.2 ^ 2)) / 2 := by
    linarith
  unfold isolatedScaledKernel
  exact mul_le_mul (Real.exp_le_exp.mpr hprior)
    (Real.exp_le_exp.mpr hlikelihood) (Real.exp_nonneg _) (Real.exp_nonneg _)

def isolatedScaledWindow (δ ε : ℝ) : Set (ℝ × ℝ) :=
  {p | |ε * p.1| < δ ∧ |ε * p.2| < δ}

def isolatedScaledDensity (profile : PeriodicSimpleRootProfile)
    (a δ ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  (isolatedScaledWindow δ ε).indicator (isolatedScaledKernel profile a ε) p

theorem isolatedScaledWindow_eventually {δ : ℝ} (hδ : 0 < δ)
    (p : ℝ × ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), p ∈ isolatedScaledWindow δ ε := by
  have hcont : ContinuousAt (fun ε : ℝ => (ε * p.1, ε * p.2)) 0 := by fun_prop
  have hopen : IsOpen (Ioo (-δ) δ ×ˢ Ioo (-δ) δ) :=
    isOpen_Ioo.prod isOpen_Ioo
  have hzero : ((0 : ℝ), (0 : ℝ)) ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ := by
    constructor <;> constructor <;> linarith
  have h := hcont.eventually (hopen.mem_nhds (by simpa using hzero))
  filter_upwards [h.filter_mono inf_le_left] with ε hε
  change |ε * p.1| < δ ∧ |ε * p.2| < δ
  exact ⟨abs_lt.mpr hε.1, abs_lt.mpr hε.2⟩

theorem isolatedScaledDensity_tendsto (profile : PeriodicSimpleRootProfile)
    (a : ℝ) {δ : ℝ} (hδ : 0 < δ) (p : ℝ × ℝ) :
    Tendsto (fun ε : ℝ => isolatedScaledDensity profile a δ ε p)
      (𝓝[>] (0 : ℝ)) (𝓝 (isolatedLimitKernel profile a p)) := by
  have heq : (fun ε : ℝ => isolatedScaledDensity profile a δ ε p) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => isolatedScaledKernel profile a ε p) := by
    filter_upwards [isolatedScaledWindow_eventually hδ p] with ε hε
    simp [isolatedScaledDensity, Set.indicator_of_mem hε]
  exact (isolatedScaledKernel_tendsto profile a p).congr' heq.symm

theorem integrable_isolated_majorant {a δ c : ℝ}
    (hδ : δ ≤ 1 / 2) (hc : 0 < c) :
    Integrable (fun p : ℝ × ℝ =>
      Real.exp (δ ^ 2 / 2 - a ^ 2 / 4) *
        Real.exp (-((1 - δ) ^ 2 * (c ^ 2 * p.1 ^ 2 + p.2 ^ 2)) / 2)) volume := by
  let b₁ : ℝ := (1 - δ) ^ 2 * c ^ 2 / 2
  let b₂ : ℝ := (1 - δ) ^ 2 / 2
  have hscale : 0 < 1 - δ := by linarith
  have hb₁ : 0 < b₁ := by dsimp [b₁]; positivity
  have hb₂ : 0 < b₂ := by dsimp [b₂]; positivity
  have h := (integrable_twoNormalGaussianProfile hb₁ hb₂).const_mul
    (Real.exp (δ ^ 2 / 2 - a ^ 2 / 4))
  convert h using 1
  funext p
  unfold twoNormalGaussianProfile b₁ b₂
  simp only [← Real.exp_add]
  congr 1
  ring_nf

theorem isolatedScaledDensity_integral_tendsto
    (profile : PeriodicSimpleRootProfile) {a δ c : ℝ}
    (ha : profile.g a = 0) (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) (hc : 0 < c)
    (henergy : ∀ u v : ℝ, |u| < δ → |v| < δ →
      (1 - δ) ^ 2 * (c ^ 2 * u ^ 2 + v ^ 2) ≤
        profile.energy (isolatedTubeCoordinate a u v)) :
    Tendsto (fun ε : ℝ =>
      ∫ p : ℝ × ℝ, isolatedScaledDensity profile a δ ε p ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, isolatedLimitKernel profile a p ∂volume)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ × ℝ => Real.exp (δ ^ 2 / 2 - a ^ 2 / 4) *
      Real.exp (-((1 - δ) ^ 2 * (c ^ 2 * p.1 ^ 2 + p.2 ^ 2)) / 2))
  · filter_upwards with ε
    have hkernel : Continuous (isolatedScaledKernel profile a ε) := by
      unfold isolatedScaledKernel scaledRootResidual
      have hd : Continuous (dslope profile.g a) := by
        apply continuousOn_univ.mp
        exact (continuousOn_dslope (s := Set.univ) (by simp)).2
          ⟨profile.contDiff_three.continuous.continuousOn,
            profile.contDiff_three.differentiable (by norm_num) a⟩
      fun_prop
    have hset : MeasurableSet (isolatedScaledWindow δ ε) := by
      unfold isolatedScaledWindow
      exact (measurableSet_lt (by fun_prop : Measurable fun p : ℝ × ℝ => |ε * p.1|)
        measurable_const).inter
        (measurableSet_lt (by fun_prop : Measurable fun p : ℝ × ℝ => |ε * p.2|)
          measurable_const)
    exact hkernel.aestronglyMeasurable.indicator hset
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · by_cases hp : p ∈ isolatedScaledWindow δ ε
      · simpa [isolatedScaledDensity, Set.indicator_of_mem hp] using
          isolatedScaledKernel_le_majorant profile ha hε hδ henergy hp.1 hp.2
      · simp [isolatedScaledDensity, Set.indicator_of_notMem hp]
        positivity
    · unfold isolatedScaledDensity isolatedScaledKernel
      by_cases hp : p ∈ isolatedScaledWindow δ ε
      · rw [Set.indicator_of_mem hp]
        exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
      · simp [Set.indicator_of_notMem hp]
  · exact integrable_isolated_majorant hδhalf hc
  · exact Filter.Eventually.of_forall fun p => isolatedScaledDensity_tendsto profile a hδ p

/-- The local coefficient retains the actual root derivative. The Gaussian
normalization cancels the two-dimensional normal integral exactly. -/
theorem normalized_integral_isolatedLimitKernel
    (profile : PeriodicSimpleRootProfile) {a : ℝ}
    (ha : profile.g a = 0) :
    VPSP.P2NSRSGaussianDensityPrior.standardGaussianNormalizingConstant 2 *
      (∫ p : ℝ × ℝ, isolatedLimitKernel profile a p ∂volume) =
        Real.exp (-(a ^ 2 + 1) / 2) / |deriv profile.g a| := by
  obtain ⟨γ, hγ, hderiv⟩ := profile.root_derivative_lower
  have hdabs : 0 < |deriv profile.g a| := lt_of_lt_of_le hγ (hderiv a ha)
  have hd : deriv profile.g a ≠ 0 := by
    intro hz
    simp [hz] at hdabs
  have hfunction : isolatedLimitKernel profile a =
      fun p : ℝ × ℝ => Real.exp (-(a ^ 2 + 1) / 2) *
        twoNormalGaussianProfile ((deriv profile.g a) ^ 2 / 2) (1 / 2) p := by
    funext p
    unfold isolatedLimitKernel twoNormalGaussianProfile
    simp only [← Real.exp_add]
    congr 1
    ring_nf
  rw [hfunction, integral_const_mul, integral_twoNormalGaussianProfile]
  have hroot : Real.sqrt (Real.pi / ((deriv profile.g a) ^ 2 / 2)) *
      Real.sqrt (Real.pi / (1 / 2 : ℝ)) =
        2 * Real.pi / |deriv profile.g a| := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ Real.pi / ((deriv profile.g a) ^ 2 / 2))]
    have harg : Real.pi / ((deriv profile.g a) ^ 2 / 2) *
        (Real.pi / (1 / 2 : ℝ)) =
        (2 * Real.pi / |deriv profile.g a|) ^ 2 := by
      field_simp [hd, abs_ne_zero.mpr hd]
      nlinarith [sq_abs (deriv profile.g a)]
    rw [harg, Real.sqrt_sq_eq_abs, abs_of_nonneg]
    exact div_nonneg (mul_nonneg (by norm_num) Real.pi_nonneg) hdabs.le
  rw [hroot]
  unfold VPSP.P2NSRSGaussianDensityPrior.standardGaussianNormalizingConstant
  have hπ : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  norm_num
  field_simp [hπ, abs_ne_zero.mpr hd]

theorem normalized_isolatedScaledDensity_integral_tendsto
    (profile : PeriodicSimpleRootProfile) {a δ c : ℝ}
    (ha : profile.g a = 0) (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) (hc : 0 < c)
    (henergy : ∀ u v : ℝ, |u| < δ → |v| < δ →
      (1 - δ) ^ 2 * (c ^ 2 * u ^ 2 + v ^ 2) ≤
        profile.energy (isolatedTubeCoordinate a u v)) :
    Tendsto (fun ε : ℝ =>
      VPSP.P2NSRSGaussianDensityPrior.standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ, isolatedScaledDensity profile a δ ε p ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp (-(a ^ 2 + 1) / 2) / |deriv profile.g a|)) := by
  have h := (isolatedScaledDensity_integral_tendsto profile ha hδ hδhalf hc henergy).const_mul
    (VPSP.P2NSRSGaussianDensityPrior.standardGaussianNormalizingConstant 2)
  simpa [normalized_integral_isolatedLimitKernel profile ha] using h

theorem deriv_periodicRootPoint (profile : PeriodicSimpleRootProfile)
    (r : ℝ) (n : ℤ) :
    deriv profile.g (profile.periodicRootPoint r n) = deriv profile.g r := by
  have hperiod : Function.Periodic (deriv profile.g) profile.period :=
    profile.deriv_periodic
  have h := (hperiod.int_mul n) r
  convert h using 1; simp [periodicRootPoint, mul_comm]

/-- The derivative-derived common coercivity radius itself separates all
distinct physical roots, including roots in adjacent period cells. -/
theorem exists_uniform_root_separation (profile : PeriodicSimpleRootProfile) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ a b : ℝ,
      a ∈ profile.repeatedRoots → b ∈ profile.repeatedRoots →
        a ≠ b → σ ≤ |a - b| := by
  obtain ⟨σ, c, hσ, hc, hlocal⟩ :=
    VPSP.N2ProfileClassFGeometry20260927.exists_uniform_periodic_root_coercivity profile
  refine ⟨σ, hσ, ?_⟩
  intro a b ha hb hab
  obtain ⟨n, r, hr, rfl⟩ := ha
  by_contra hnot
  have hclose : |b - profile.periodicRootPoint r n| < σ := by
    have hlt : |profile.periodicRootPoint r n - b| < σ := lt_of_not_ge hnot
    simpa [abs_sub_comm] using hlt
  have hzero : profile.g b = 0 := (profile.mem_repeatedRoots_iff b).1 hb
  have hcoercive := hlocal r hr n (b - profile.periodicRootPoint r n) hclose
  have hzero_bound : c * |b - profile.periodicRootPoint r n| ≤ 0 := by
    simpa [hzero] using hcoercive
  have hpos : 0 < |b - profile.periodicRootPoint r n| :=
    abs_pos.mpr (sub_ne_zero.mpr hab.symm)
  nlinarith

def physicalRootBox (a ρ : ℝ) : Set (ℝ × ℝ) :=
  {z | |z.1 - a| < ρ ∧ |z.2 - 1| < ρ}

/-- Half the common root separation makes every pair of physical boxes
disjoint. The vertical window also keeps these boxes away from the sheet
when `ρ ≤ 1/4`, as used by the cemetery partition. -/
theorem physicalRootBox_disjoint_of_separation
    {a b σ ρ : ℝ} (hsep : σ ≤ |a - b|) (hrho : 2 * ρ ≤ σ) :
    Disjoint (physicalRootBox a ρ) (physicalRootBox b ρ) := by
  apply Set.disjoint_left.mpr
  intro z hza hzb
  have htri : |a - b| ≤ |a - z.1| + |z.1 - b| := by
    simpa only [sub_add_sub_cancel] using abs_sub_le a z.1 b
  have hsum : |a - z.1| + |z.1 - b| < 2 * ρ := by
    change |z.1 - a| < ρ ∧ |z.2 - 1| < ρ at hza
    change |z.1 - b| < ρ ∧ |z.2 - 1| < ρ at hzb
    rw [abs_sub_comm a z.1]
    linarith [hza.1, hzb.1]
  linarith

/-- Gaussian summability for a shifted lattice with any positive period.
Unlike the sine model, neither the period nor the representative is fixed. -/
theorem summable_periodicRoot_gaussian
    (profile : PeriodicSimpleRootProfile) (r : ℝ) :
    Summable (fun n : ℤ =>
      Real.exp (-(profile.periodicRootPoint r n) ^ 2 / 4)) := by
  have hT : 0 < profile.period ^ 2 / (8 * Real.pi) := by
    have := profile.period_pos
    positivity
  have htheta := summable_pow_mul_jacobiTheta₂_term_bound 0 hT 0
  have hbase : Summable (fun n : ℤ =>
      Real.exp (-((n : ℝ) ^ 2 * profile.period ^ 2) / 8)) := by
    convert htheta using 1
    ext n
    simp only [pow_zero, one_mul, mul_zero]
    congr 1
    field_simp [Real.pi_ne_zero]
    ring
  have hscaled : Summable (fun n : ℤ =>
      Real.exp (r ^ 2 / 4) *
        Real.exp (-((n : ℝ) ^ 2 * profile.period ^ 2) / 8)) :=
    hbase.mul_left _
  apply hscaled.of_nonneg_of_le (fun n => Real.exp_nonneg _)
  intro n
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  unfold periodicRootPoint
  nlinarith [sq_nonneg (2 * r + (n : ℝ) * profile.period)]

/-- The finite root catalogue times the integer lattice has a summable
Gaussian envelope, with the root position and period kept symbolic. -/
theorem summable_all_periodicRoot_gaussian
    (profile : PeriodicSimpleRootProfile) :
    Summable (fun i : (↑profile.roots : Type) × ℤ =>
      Real.exp (-(profile.periodicRootPoint i.1.1 i.2) ^ 2 / 4)) := by
  apply (summable_prod_of_nonneg (fun _ => Real.exp_nonneg _)).2
  constructor
  · intro r
    exact summable_periodicRoot_gaussian profile r.1
  · exact Summable.of_finite

theorem summable_all_periodicRoot_prior_majorant
    (profile : PeriodicSimpleRootProfile) (δ : ℝ) :
    Summable (fun i : (↑profile.roots : Type) × ℤ =>
      Real.exp (δ ^ 2 / 2 -
        (profile.periodicRootPoint i.1.1 i.2) ^ 2 / 4)) := by
  have h := (summable_all_periodicRoot_gaussian profile).mul_left
    (Real.exp (δ ^ 2 / 2))
  apply h.congr
  intro i
  rw [← Real.exp_add]
  ring

#print axioms VPSP.N2ProfileClassIsolatedAtoms20260927.isolatedScaledDensity_integral_tendsto
#print axioms VPSP.N2ProfileClassIsolatedAtoms20260927.normalized_integral_isolatedLimitKernel
#print axioms VPSP.N2ProfileClassIsolatedAtoms20260927.summable_all_periodicRoot_prior_majorant

end
end VPSP.N2ProfileClassIsolatedAtoms20260927
