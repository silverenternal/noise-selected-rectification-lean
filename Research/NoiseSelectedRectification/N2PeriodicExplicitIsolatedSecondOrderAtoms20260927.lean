import Research.NoiseSelectedRectification.N2PeriodicExplicitCellwiseGaussianCoefficient20260927
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! Analytic atoms for the second-order mass of an explicit isolated cell. -/

namespace VPSP.N2PeriodicExplicitIsolatedSecondOrderAtoms20260927

open Filter MeasureTheory Set Topology
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P1TwoNormalGaussianMass
open VPSP.N2PeriodicExplicitCellwiseGaussianCoefficient20260927
open VPSP.P2NSRSGaussianDensityPrior

noncomputable section

def isolatedScaledWindow (epsilon : ℝ) : Set (ℝ × ℝ) :=
  {p | |epsilon * p.1| < 1 / 4 ∧ |epsilon * p.2| < 1 / 2}

def isolatedScaledRawKernel (n : ℤ) (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(((n : ℝ) + epsilon * p.1) ^ 2 + (1 + epsilon * p.2) ^ 2) / 2) *
    Real.exp (-((1 + epsilon * p.2) ^ 2 *
      ((Real.pi * p.1 * Real.sinc (Real.pi * (epsilon * p.1))) ^ 2 + p.2 ^ 2)) / 2)

def isolatedScaledDensity (n : ℤ) (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  (isolatedScaledWindow epsilon).indicator (isolatedScaledRawKernel n epsilon) p

def isolatedScaledLimitKernel (n : ℤ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-((n : ℝ) ^ 2 + 1) / 2) *
    Real.exp (-((Real.pi * p.1) ^ 2 + p.2 ^ 2) / 2)

theorem sin_eq_mul_sinc (x : ℝ) : Real.sin x = x * Real.sinc x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.sinc_of_ne_zero hx]
    field_simp

theorem isolatedScaledRawKernel_zero (n : ℤ) (p : ℝ × ℝ) :
    isolatedScaledRawKernel n 0 p = isolatedScaledLimitKernel n p := by
  simp [isolatedScaledRawKernel, isolatedScaledLimitKernel]

theorem continuous_isolatedScaledRawKernel (n : ℤ) (p : ℝ × ℝ) :
    Continuous (fun epsilon : ℝ => isolatedScaledRawKernel n epsilon p) := by
  unfold isolatedScaledRawKernel
  fun_prop

theorem isolatedScaledRawKernel_tendsto (n : ℤ) (p : ℝ × ℝ) :
    Tendsto (fun epsilon : ℝ => isolatedScaledRawKernel n epsilon p)
      (𝓝[>] (0 : ℝ)) (𝓝 (isolatedScaledLimitKernel n p)) := by
  rw [← isolatedScaledRawKernel_zero]
  exact (continuous_isolatedScaledRawKernel n p).continuousAt.tendsto.mono_left inf_le_left

theorem isolatedScaledWindow_eventually (p : ℝ × ℝ) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), p ∈ isolatedScaledWindow epsilon := by
  have hcont : ContinuousAt (fun epsilon : ℝ => (epsilon * p.1, epsilon * p.2)) 0 := by
    fun_prop
  have hopen : IsOpen (Ioo (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)) :=
    isOpen_Ioo.prod isOpen_Ioo
  have hzero : ((0 : ℝ), (0 : ℝ)) ∈
      Ioo (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
    constructor <;> constructor <;> norm_num
  have h : ∀ᶠ epsilon : ℝ in 𝓝 (0 : ℝ),
      (epsilon * p.1, epsilon * p.2) ∈
        Ioo (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2) :=
    hcont.eventually (hopen.mem_nhds (by simpa only [zero_mul] using hzero))
  filter_upwards [h.filter_mono inf_le_left] with epsilon hepsilon
  change |epsilon * p.1| < 1 / 4 ∧ |epsilon * p.2| < 1 / 2
  exact ⟨abs_lt.mpr hepsilon.1, abs_lt.mpr hepsilon.2⟩

theorem isolatedScaledDensity_tendsto (n : ℤ) (p : ℝ × ℝ) :
    Tendsto (fun epsilon : ℝ => isolatedScaledDensity n epsilon p)
      (𝓝[>] (0 : ℝ)) (𝓝 (isolatedScaledLimitKernel n p)) := by
  have hevent := isolatedScaledWindow_eventually p
  have hfun : (fun epsilon : ℝ => isolatedScaledDensity n epsilon p) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun epsilon => isolatedScaledRawKernel n epsilon p) := by
    filter_upwards [hevent] with epsilon hepsilon
    simp [isolatedScaledDensity, Set.indicator_of_mem hepsilon]
  exact (isolatedScaledRawKernel_tendsto n p).congr' hfun.symm

theorem isolatedScaled_energy_identity (n : ℤ) {epsilon : ℝ} (hepsilon : epsilon ≠ 0)
    (p : ℝ × ℝ) :
    periodicMixedEnergy (periodicIsolatedTubeCoordinate n
      (epsilon * p.1, epsilon * p.2)) / epsilon ^ 2 =
      (1 + epsilon * p.2) ^ 2 *
        ((Real.pi * p.1 * Real.sinc (Real.pi * (epsilon * p.1))) ^ 2 + p.2 ^ 2) := by
  rw [periodicMixedEnergy_at_isolated, sin_eq_mul_sinc]
  field_simp

theorem isolatedScaled_prior_identity (n : ℤ) (epsilon : ℝ) (p : ℝ × ℝ) :
    periodicGaussianPrior (periodicIsolatedTubeCoordinate n
      (epsilon * p.1, epsilon * p.2)) =
      Real.exp (-(((n : ℝ) + epsilon * p.1) ^ 2 + (1 + epsilon * p.2) ^ 2) / 2) :=
  rfl

theorem isolatedScaled_posterior_identity (n : ℤ) {epsilon : ℝ} (hepsilon : epsilon ≠ 0)
    (p : ℝ × ℝ) :
    periodicPosteriorDensity epsilon
      (periodicIsolatedTubeCoordinate n (epsilon * p.1, epsilon * p.2)) =
        isolatedScaledRawKernel n epsilon p := by
  unfold periodicPosteriorDensity periodicAmbientLikelihood isolatedScaledRawKernel
  rw [isolatedScaled_prior_identity, ← isolatedScaled_energy_identity n hepsilon p]
  congr 1
  congr 1
  ring

def isolatedScaledMajorant (i : ℕ) (p : ℝ × ℝ) : ℝ :=
  (Real.exp (1 / 32 : ℝ) * periodicIsolatedGaussianBudget i) *
    twoNormalGaussianProfile (1 / 2) (1 / 8) p

theorem integrable_isolatedScaledMajorant (i : ℕ) :
    Integrable (isolatedScaledMajorant i) volume := by
  have h := integrable_twoNormalGaussianProfile
    (b₁ := (1 / 2 : ℝ)) (b₂ := (1 / 8 : ℝ)) (by norm_num) (by norm_num)
  exact h.const_mul _

theorem isolatedScaledWindow_coordinateBox {epsilon : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ isolatedScaledWindow epsilon) :
    (epsilon * p.1, epsilon * p.2) ∈ periodicIsolatedCoordinateBox := by
  change |epsilon * p.1| < 1 / 4 ∧ |epsilon * p.2| < 1 / 2 at hp
  change (epsilon * p.1 ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)) ∧
    (epsilon * p.2 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2))
  exact ⟨⟨(abs_lt.mp hp.1).1.le, (abs_lt.mp hp.1).2.le⟩,
    ⟨(abs_lt.mp hp.2).1.le, (abs_lt.mp hp.2).2.le⟩⟩

theorem isolatedScaledRawKernel_le_majorant (i : ℕ) {epsilon : ℝ}
    (hepsilon : epsilon ≠ 0) {p : ℝ × ℝ}
    (hp : p ∈ isolatedScaledWindow epsilon) :
    isolatedScaledRawKernel (periodicIsolatedIndex i) epsilon p ≤
      isolatedScaledMajorant i p := by
  have hcoord := isolatedScaledWindow_coordinateBox hp
  have hprior := periodicGaussianPrior_coordinate_le_isolatedBudget (i := i) hcoord
  have henergy := periodicIsolatedCoordinate_energy_lower (periodicIsolatedIndex i) hcoord
  rw [periodicIsolatedCoordinateResidual_sq] at henergy
  have hepssq : 0 < epsilon ^ 2 := sq_pos_of_ne_zero hepsilon
  have hscaled : p.1 ^ 2 + p.2 ^ 2 / 4 ≤
      periodicMixedEnergy (periodicIsolatedTubeCoordinate (periodicIsolatedIndex i)
        (epsilon * p.1, epsilon * p.2)) / epsilon ^ 2 := by
    have hdiv := (div_le_div_of_nonneg_right henergy hepssq.le)
    calc
      p.1 ^ 2 + p.2 ^ 2 / 4 =
          ((2 / 2 : ℝ) ^ 2 * (epsilon * p.1) ^ 2 +
            (1 / 2 : ℝ) ^ 2 * (epsilon * p.2) ^ 2) / epsilon ^ 2 := by
          field_simp
          ring
      _ ≤ _ := by simpa using hdiv
  have hlikelihood : periodicAmbientLikelihood epsilon
      (periodicIsolatedTubeCoordinate (periodicIsolatedIndex i)
        (epsilon * p.1, epsilon * p.2)) ≤
        twoNormalGaussianProfile (1 / 2) (1 / 8) p := by
    unfold periodicAmbientLikelihood
    unfold twoNormalGaussianProfile
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hneg := neg_le_neg hscaled
    calc
      -periodicMixedEnergy (periodicIsolatedTubeCoordinate (periodicIsolatedIndex i)
          (epsilon * p.1, epsilon * p.2)) / (2 * epsilon ^ 2) =
          -(periodicMixedEnergy (periodicIsolatedTubeCoordinate (periodicIsolatedIndex i)
            (epsilon * p.1, epsilon * p.2)) / epsilon ^ 2) / 2 := by ring
      _ ≤ -(p.1 ^ 2 + p.2 ^ 2 / 4) / 2 := by linarith
      _ = -(1 / 2 * p.1 ^ 2) + -(1 / 8 * p.2 ^ 2) := by ring
  rw [← isolatedScaled_posterior_identity (periodicIsolatedIndex i) hepsilon p]
  unfold periodicPosteriorDensity isolatedScaledMajorant
  exact mul_le_mul hprior hlikelihood (Real.exp_nonneg _)
    (le_trans (periodicGaussianPrior_nonneg _) hprior)

theorem measurableSet_isolatedScaledWindow (epsilon : ℝ) :
    MeasurableSet (isolatedScaledWindow epsilon) := by
  have hfirst : Measurable (fun p : ℝ × ℝ => |epsilon * p.1|) := by fun_prop
  have hsecond : Measurable (fun p : ℝ × ℝ => |epsilon * p.2|) := by fun_prop
  change MeasurableSet ({p : ℝ × ℝ | |epsilon * p.1| < 1 / 4} ∩
    {p : ℝ × ℝ | |epsilon * p.2| < 1 / 2})
  exact (measurableSet_lt hfirst measurable_const).inter
    (measurableSet_lt hsecond measurable_const)

theorem continuous_isolatedScaledRawKernel_p (n : ℤ) (epsilon : ℝ) :
    Continuous (isolatedScaledRawKernel n epsilon) := by
  unfold isolatedScaledRawKernel
  fun_prop

theorem aestronglyMeasurable_isolatedScaledDensity (n : ℤ) (epsilon : ℝ) :
    AEStronglyMeasurable (isolatedScaledDensity n epsilon) volume := by
  unfold isolatedScaledDensity
  exact (continuous_isolatedScaledRawKernel_p n epsilon).aestronglyMeasurable.indicator
    (measurableSet_isolatedScaledWindow epsilon)

theorem isolatedScaledDensity_nonneg (n : ℤ) (epsilon : ℝ) (p : ℝ × ℝ) :
    0 ≤ isolatedScaledDensity n epsilon p := by
  unfold isolatedScaledDensity isolatedScaledRawKernel
  by_cases hp : p ∈ isolatedScaledWindow epsilon
  · simp [Set.indicator_of_mem hp, mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)]
  · simp [Set.indicator_of_notMem hp]

theorem isolatedScaledDensity_le_majorant (i : ℕ) {epsilon : ℝ}
    (hepsilon : epsilon ≠ 0) (p : ℝ × ℝ) :
    isolatedScaledDensity (periodicIsolatedIndex i) epsilon p ≤
      isolatedScaledMajorant i p := by
  by_cases hp : p ∈ isolatedScaledWindow epsilon
  · simpa [isolatedScaledDensity, Set.indicator_of_mem hp] using
      isolatedScaledRawKernel_le_majorant i hepsilon hp
  · rw [isolatedScaledDensity, Set.indicator_of_notMem hp]
    unfold isolatedScaledMajorant periodicIsolatedGaussianBudget twoNormalGaussianProfile
    positivity

theorem isolatedScaledDensity_integral_tendsto (i : ℕ) :
    Tendsto (fun epsilon : ℝ =>
      ∫ p : ℝ × ℝ, isolatedScaledDensity (periodicIsolatedIndex i) epsilon p ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, isolatedScaledLimitKernel (periodicIsolatedIndex i) p ∂volume)) := by
  apply tendsto_integral_filter_of_dominated_convergence (isolatedScaledMajorant i)
  · exact Filter.Eventually.of_forall fun epsilon =>
      aestronglyMeasurable_isolatedScaledDensity _ _
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (isolatedScaledDensity_nonneg _ _ _)]
      exact isolatedScaledDensity_le_majorant i (ne_of_gt hepsilon) p
  · exact integrable_isolatedScaledMajorant i
  · exact Filter.Eventually.of_forall fun p => isolatedScaledDensity_tendsto _ p

def isolatedCoordinateOpenBox : Set (ℝ × ℝ) :=
  Ioo (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)

theorem measurableSet_isolatedCoordinateOpenBox :
    MeasurableSet isolatedCoordinateOpenBox :=
  measurableSet_Ioo.prod measurableSet_Ioo

theorem isolatedTranslation_image_openBox (n : ℤ) :
    periodicIsolatedTubeCoordinate n '' isolatedCoordinateOpenBox =
      periodicIsolatedTube n := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    dsimp [periodicIsolatedTube, periodicIsolatedTubeCoordinate,
      isolatedCoordinateOpenBox, Set.mem_prod, Set.mem_Ioo] at hp ⊢
    constructor <;> constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  · intro hx
    refine ⟨(x.1 - (n : ℝ), x.2 - 1), ?_, ?_⟩
    · dsimp [periodicIsolatedTube, isolatedCoordinateOpenBox,
        Set.mem_prod, Set.mem_Ioo] at hx ⊢
      constructor <;> constructor <;> linarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
    · ext <;> simp [periodicIsolatedTubeCoordinate]

def isolatedRescaling (epsilon : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (epsilon * p.1, epsilon * p.2)

def isolatedRescalingDerivative (epsilon : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![epsilon, 0; 0, epsilon]).toContinuousLinearMap

theorem hasFDerivAt_isolatedRescaling (epsilon : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (isolatedRescaling epsilon) (isolatedRescalingDerivative epsilon) p := by
  have hfirst : HasFDerivAt (fun q : ℝ × ℝ => epsilon * q.1)
      (epsilon • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    simpa [smul_eq_mul] using (hasFDerivAt_fst (p := p)).const_mul epsilon
  have hsecond : HasFDerivAt (fun q : ℝ × ℝ => epsilon * q.2)
      (epsilon • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa [smul_eq_mul] using (hasFDerivAt_snd (p := p)).const_mul epsilon
  unfold isolatedRescaling isolatedRescalingDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert HasFDerivAt.prodMk hfirst hsecond using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro w
  apply Prod.ext <;> simp [smul_eq_mul]

theorem isolatedRescalingDerivative_det (epsilon : ℝ) :
    (isolatedRescalingDerivative epsilon).det = epsilon ^ 2 := by
  unfold isolatedRescalingDerivative
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

theorem isolatedRescaling_bijective {epsilon : ℝ} (hepsilon : epsilon ≠ 0) :
    Function.Bijective (isolatedRescaling epsilon) := by
  constructor
  · intro p q hpq
    apply Prod.ext
    · exact mul_left_cancel₀ hepsilon (by simpa [isolatedRescaling] using congrArg Prod.fst hpq)
    · exact mul_left_cancel₀ hepsilon (by simpa [isolatedRescaling] using congrArg Prod.snd hpq)
  · intro x
    refine ⟨(x.1 / epsilon, x.2 / epsilon), ?_⟩
    ext <;> simp [isolatedRescaling, mul_div_cancel₀ _ hepsilon]

theorem isolatedRescaling_image_window {epsilon : ℝ} (hepsilon : epsilon ≠ 0) :
    isolatedRescaling epsilon '' isolatedScaledWindow epsilon = isolatedCoordinateOpenBox := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    dsimp [isolatedCoordinateOpenBox, isolatedScaledWindow, isolatedRescaling,
      Set.mem_prod, Set.mem_Ioo] at hp ⊢
    exact ⟨abs_lt.mp hp.1, abs_lt.mp hp.2⟩
  · intro hx
    refine ⟨(x.1 / epsilon, x.2 / epsilon), ?_, ?_⟩
    · change |epsilon * (x.1 / epsilon)| < 1 / 4 ∧
        |epsilon * (x.2 / epsilon)| < 1 / 2
      rw [mul_div_cancel₀ _ hepsilon, mul_div_cancel₀ _ hepsilon]
      have hx' : x.1 ∈ Ioo (-(1 / 4 : ℝ)) (1 / 4) ∧
          x.2 ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
        simpa [isolatedCoordinateOpenBox] using hx
      exact ⟨abs_lt.mpr hx'.1, abs_lt.mpr hx'.2⟩
    · ext <;> simp [isolatedRescaling, mul_div_cancel₀ _ hepsilon]

theorem isolatedTube_integral_eq_epsilon_sq_mul_scaledDensity
    (n : ℤ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ x in periodicIsolatedTube n, periodicPosteriorDensity epsilon x ∂volume) =
      epsilon ^ 2 * ∫ p : ℝ × ℝ, isolatedScaledDensity n epsilon p ∂volume := by
  have htranslation := integralOn_periodicIsolatedTubeImage_eq_comp n
    isolatedCoordinateOpenBox measurableSet_isolatedCoordinateOpenBox
    (periodicPosteriorDensity epsilon)
  rw [isolatedTranslation_image_openBox] at htranslation
  have hrescaling := VPSP.P1TwoVariableTubeJacobian.integralOn_image_eq_integralOn_abs_det_fderiv_mul
    (isolatedRescaling epsilon) (fun _ => isolatedRescalingDerivative epsilon)
    (isolatedScaledWindow epsilon) (measurableSet_isolatedScaledWindow epsilon)
    (fun p _ => (hasFDerivAt_isolatedRescaling epsilon p).hasFDerivWithinAt)
    ((isolatedRescaling_bijective (ne_of_gt hepsilon)).injective.injOn)
    (fun z => periodicPosteriorDensity epsilon (periodicIsolatedTubeCoordinate n z))
  rw [isolatedRescaling_image_window (ne_of_gt hepsilon)] at hrescaling
  calc
    (∫ x in periodicIsolatedTube n, periodicPosteriorDensity epsilon x ∂volume) =
        ∫ z in isolatedCoordinateOpenBox,
          periodicPosteriorDensity epsilon (periodicIsolatedTubeCoordinate n z) ∂volume :=
      htranslation
    _ = ∫ p in isolatedScaledWindow epsilon,
          |(isolatedRescalingDerivative epsilon).det| *
            periodicPosteriorDensity epsilon
              (periodicIsolatedTubeCoordinate n (isolatedRescaling epsilon p)) ∂volume :=
      hrescaling
    _ = epsilon ^ 2 * ∫ p in isolatedScaledWindow epsilon,
          isolatedScaledRawKernel n epsilon p ∂volume := by
      rw [isolatedRescalingDerivative_det, abs_of_pos (sq_pos_of_pos hepsilon),
        ← integral_const_mul]
      apply setIntegral_congr_fun (measurableSet_isolatedScaledWindow epsilon)
      intro p hp
      simp only [isolatedRescaling]
      exact congrArg (fun x : ℝ => epsilon ^ 2 * x)
        (isolatedScaled_posterior_identity n (ne_of_gt hepsilon) p)
    _ = epsilon ^ 2 * ∫ p : ℝ × ℝ, isolatedScaledDensity n epsilon p ∂volume := by
      congr 1
      unfold isolatedScaledDensity
      exact (integral_indicator (measurableSet_isolatedScaledWindow epsilon)).symm

theorem isolatedTube_secondOrder_tendsto (i : ℕ) :
    Tendsto (fun epsilon : ℝ => (epsilon ^ 2)⁻¹ *
      ∫ x in periodicIsolatedTube (periodicIsolatedIndex i),
        periodicPosteriorDensity epsilon x ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ,
        isolatedScaledLimitKernel (periodicIsolatedIndex i) p ∂volume)) := by
  have hidentity : (fun epsilon : ℝ => (epsilon ^ 2)⁻¹ *
      ∫ x in periodicIsolatedTube (periodicIsolatedIndex i),
        periodicPosteriorDensity epsilon x ∂volume) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun epsilon => ∫ p : ℝ × ℝ,
        isolatedScaledDensity (periodicIsolatedIndex i) epsilon p ∂volume) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hpos : 0 < epsilon := hepsilon
    rw [isolatedTube_integral_eq_epsilon_sq_mul_scaledDensity
      (periodicIsolatedIndex i) hpos]
    field_simp [ne_of_gt hpos]
  exact (isolatedScaledDensity_integral_tendsto i).congr' hidentity.symm

/-- Exact second-order coefficient for a fixed isolated cell of the separate
explicit Plane atlas, expressed as a genuine two-dimensional Gaussian
integral. The sheet's first-order coefficient is a different theorem. -/
theorem periodicExplicitGaussianIsolatedCell_secondOrder_tendsto (i : ℕ) :
    Tendsto (fun epsilon : ℝ => (epsilon ^ 2)⁻¹ *
      periodicExplicitGaussianCellMass epsilon (i + 1))
      (𝓝[>] (0 : ℝ))
      (𝓝 (standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ,
          isolatedScaledLimitKernel (periodicIsolatedIndex i) p ∂volume)) := by
  have hlimit := (isolatedTube_secondOrder_tendsto i).const_mul
    (standardGaussianNormalizingConstant 2)
  have hidentity : (fun epsilon : ℝ => (epsilon ^ 2)⁻¹ *
      periodicExplicitGaussianCellMass epsilon (i + 1)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun epsilon => standardGaussianNormalizingConstant 2 *
        ((epsilon ^ 2)⁻¹ * ∫ x in periodicIsolatedTube (periodicIsolatedIndex i),
          periodicPosteriorDensity epsilon x ∂volume)) := by
    exact Filter.Eventually.of_forall fun epsilon => by
      dsimp only
      rw [periodicExplicitGaussianCellMass_eq_P1Cell]
      change (epsilon ^ 2)⁻¹ * (standardGaussianNormalizingConstant 2 *
        ∫ x in periodicIsolatedTube (periodicIsolatedIndex i),
          periodicPosteriorDensity epsilon x ∂volume) = _
      ring
  exact hlimit.congr' hidentity.symm

theorem integral_isolatedScaledLimitKernel (n : ℤ) :
    (∫ p : ℝ × ℝ, isolatedScaledLimitKernel n p ∂volume) =
      2 * Real.exp (-((n : ℝ) ^ 2 + 1) / 2) := by
  have hfunction : isolatedScaledLimitKernel n =
      fun p : ℝ × ℝ => Real.exp (-((n : ℝ) ^ 2 + 1) / 2) *
        twoNormalGaussianProfile (Real.pi ^ 2 / 2) (1 / 2) p := by
    funext p
    unfold isolatedScaledLimitKernel twoNormalGaussianProfile
    congr 1
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfunction, integral_const_mul, integral_twoNormalGaussianProfile]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hroot : Real.sqrt (Real.pi / (Real.pi ^ 2 / 2)) *
      Real.sqrt (Real.pi / (1 / 2 : ℝ)) = 2 := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ Real.pi / (Real.pi ^ 2 / 2))]
    have harg : Real.pi / (Real.pi ^ 2 / 2) * (Real.pi / (1 / 2 : ℝ)) = 4 := by
      field_simp
      ring
    rw [harg]
    norm_num
  rw [hroot]
  ring

theorem periodicExplicitGaussianIsolatedCell_secondOrder_tendsto_explicit (i : ℕ) :
    Tendsto (fun epsilon : ℝ => (epsilon ^ 2)⁻¹ *
      periodicExplicitGaussianCellMass epsilon (i + 1))
      (𝓝[>] (0 : ℝ))
      (𝓝 (standardGaussianNormalizingConstant 2 *
        (2 * Real.exp (-((periodicIsolatedIndex i : ℝ) ^ 2 + 1) / 2)))) := by
  simpa only [integral_isolatedScaledLimitKernel] using
    periodicExplicitGaussianIsolatedCell_secondOrder_tendsto i

theorem periodicExplicitGaussianIsolatedCell_secondOrder_tendsto_normalized (i : ℕ) :
    Tendsto (fun epsilon : ℝ => (epsilon ^ 2)⁻¹ *
      periodicExplicitGaussianCellMass epsilon (i + 1))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp (-((periodicIsolatedIndex i : ℝ) ^ 2 + 1) / 2) / Real.pi)) := by
  convert periodicExplicitGaussianIsolatedCell_secondOrder_tendsto_explicit i using 1
  unfold standardGaussianNormalizingConstant
  norm_num
  field_simp [Real.pi_ne_zero]

#print axioms VPSP.N2PeriodicExplicitIsolatedSecondOrderAtoms20260927.periodicExplicitGaussianIsolatedCell_secondOrder_tendsto
#print axioms VPSP.N2PeriodicExplicitIsolatedSecondOrderAtoms20260927.periodicExplicitGaussianIsolatedCell_secondOrder_tendsto_explicit
#print axioms VPSP.N2PeriodicExplicitIsolatedSecondOrderAtoms20260927.periodicExplicitGaussianIsolatedCell_secondOrder_tendsto_normalized

end
end VPSP.N2PeriodicExplicitIsolatedSecondOrderAtoms20260927
