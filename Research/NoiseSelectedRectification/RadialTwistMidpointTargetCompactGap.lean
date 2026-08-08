import Research.NoiseSelectedRectification.RadialTwistMidpointRegularPhasePartition
import Research.NoiseSelectedRectification.RadialTwistMidpointNoncausticCompactIntegral

/-!
# Fixed-compact suppression away from the regular midpoint target fiber

This is the analytic complement lemma needed by the explicit half-period
partition.  It is target-relative: a compact source set that avoids the
fiber of `(1,0)` has exponentially vanishing *unscaled* positive-refresh
likelihood.  The proof retains the true `epsilon⁻²` kernel prefactor and
shows that the fixed target gap beats it.
-/

namespace VPSP.RadialTwistMidpointTargetCompactGap

open Filter Set Topology MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.PlanarEnergyNormBridge
open VPSP.RadialTwistDissipation
open VPSP.RadialTwistCoreJacobian
open VPSP.RadialTwistCoreOverlap
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistMidpointInfiniteRadialFibers
open VPSP.RadialTwistMidpointOneCirclePrelimitTail
open VPSP.RadialTwistMidpointRegularLocalFamily
open VPSP.RadialTwistMidpointRegularLocalNumerator
open VPSP.RadialTwistMidpointRegularPhasePartition

noncomputable section

def midpointFixedTarget : ℝ × ℝ := (1, 0)

def midpointTargetGap (x : ℝ × ℝ) : ℝ :=
  ‖straightInterpolation Real.pi (1 / 2 : ℝ) x - midpointFixedTarget‖

theorem continuous_midpointTargetGap : Continuous midpointTargetGap := by
  unfold midpointTargetGap midpointFixedTarget
  exact ((continuous_straightInterpolation Real.pi (1 / 2 : ℝ)).sub
    continuous_const).norm

/-- A compact set avoiding the fixed target fiber has an attained positive
target-relative gap. -/
theorem exists_pos_le_midpointTargetGap_on_compact
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKne : K.Nonempty)
    (havoid : ∀ x ∈ K,
      straightInterpolation Real.pi (1 / 2 : ℝ) x ≠ midpointFixedTarget) :
    ∃ m > 0, ∀ x ∈ K, m ≤ midpointTargetGap x := by
  obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hKne
    continuous_midpointTargetGap.continuousOn
  refine ⟨midpointTargetGap x0, ?_, fun x hx => hmin hx⟩
  exact norm_pos_iff.mpr (sub_ne_zero.mpr (havoid x0 hx0))

private theorem midpoint_target_half_gap
    {epsilon m B : ℝ} (hepsilon : epsilon ∈ Ioc (0 : ℝ) 1)
    {x : ℝ × ℝ} (hxB : ‖x‖ ≤ B)
    (hgap : m ≤ midpointTargetGap x) (hscale : epsilon ^ 2 * B ≤ m) :
    m / 2 ≤
      ‖ouContractedInterpolation Real.pi (epsilon ^ 2) (1 / 2 : ℝ) x -
        midpointFixedTarget‖ := by
  let G := ouContractedInterpolation Real.pi (epsilon ^ 2) (1 / 2 : ℝ) x
  let F := straightInterpolation Real.pi (1 / 2 : ℝ) x
  have hdiff : G - F =
      ((1 - (1 / 2 : ℝ)) * (ouRetainedScale (epsilon ^ 2) - 1)) • x := by
    dsimp [G, F]
    exact ouContractedInterpolation_sub_straightInterpolation
      Real.pi (epsilon ^ 2) (1 / 2 : ℝ) x
  have hsqrt := abs_sqrt_one_sub_sq_sub_one_le_sq hepsilon
  have hdiffnorm : ‖G - F‖ ≤ epsilon ^ 2 * B / 2 := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_mul]
    have hhalf : |1 - (1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [hhalf]
    calc
      (1 / 2 : ℝ) * |ouRetainedScale (epsilon ^ 2) - 1| * ‖x‖ ≤
          (1 / 2 : ℝ) * epsilon ^ 2 * B := by
        unfold ouRetainedScale
        gcongr
      _ = epsilon ^ 2 * B / 2 := by ring
  have htriangle : ‖F - midpointFixedTarget‖ ≤
      ‖G - midpointFixedTarget‖ + ‖G - F‖ := by
    calc
      ‖F - midpointFixedTarget‖ =
          ‖(G - midpointFixedTarget) - (G - F)‖ := by congr 1; abel
      _ ≤ ‖G - midpointFixedTarget‖ + ‖G - F‖ := norm_sub_le _ _
  dsimp [midpointTargetGap] at hgap
  dsimp [G, F] at htriangle hdiffnorm ⊢
  linarith

private theorem radiusSquared_neg (x : ℝ × ℝ) :
    radiusSquared (-x) = radiusSquared x := by
  unfold radiusSquared
  simp only [Prod.fst_neg, Prod.snd_neg]
  ring

private theorem midpoint_variance_sq (epsilon : ℝ) :
    ouPosteriorVariance (epsilon ^ 2) (1 / 2 : ℝ) = epsilon ^ 2 / 4 := by
  unfold ouPosteriorVariance
  ring

theorem midpointActualSourceKernel_sq_eq
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (x : ℝ × ℝ) :
    midpointActualSourceKernel (epsilon ^ 2) x =
      (2 / (Real.pi * epsilon ^ 2)) *
        Real.exp
          (-2 * radiusSquared
            (ouContractedInterpolation Real.pi (epsilon ^ 2)
              (1 / 2 : ℝ) x - midpointFixedTarget) / epsilon ^ 2) := by
  have hepsilon0 : epsilon ≠ 0 := ne_of_gt hepsilon
  unfold midpointActualSourceKernel additiveGaussianKernelReal midpointFixedTarget
  rw [midpoint_variance_sq]
  rw [show ((1, 0) : ℝ × ℝ) -
      ouContractedInterpolation Real.pi (epsilon ^ 2) (1 / 2 : ℝ) x =
      -(ouContractedInterpolation Real.pi (epsilon ^ 2) (1 / 2 : ℝ) x -
        (1, 0)) by abel, radiusSquared_neg]
  congr 1
  · field_simp [hepsilon0, Real.pi_ne_zero]
    ring
  · congr 1
    field_simp [hepsilon0]
    ring

private theorem tendsto_pow_mul_exp_neg_sq_atTop_zero
    {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Tendsto (fun r : ℝ => r ^ n * Real.exp (-a * r ^ 2))
      atTop (𝓝 0) := by
  have href : Tendsto (fun r : ℝ => Real.exp (-(1 / 2) * r))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg
        (by norm_num : (-(1 / 2) : ℝ) < 0))
  have hrpow :=
    (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg ha
      (n : ℝ)).tendsto_zero_of_tendsto href
  apply hrpow.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  exact congrArg (fun q : ℝ => q * Real.exp (-a * r ^ 2))
    (Real.rpow_natCast r n)

theorem midpointCompactGapEnvelope_tendsto_zero
    {m : ℝ} (hm : 0 < m) :
    Tendsto
      (fun epsilon : ℝ =>
        (2 / (Real.pi * epsilon ^ 2)) *
          Real.exp (-(m ^ 2) / (2 * epsilon ^ 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hinv : Tendsto (fun epsilon : ℝ => epsilon⁻¹)
      (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have ha : 0 < m ^ 2 / 2 := by positivity
  have htop := tendsto_pow_mul_exp_neg_sq_atTop_zero ha 2
  have hcomp := htop.comp hinv
  have hscaled := (hcomp.const_mul (2 / Real.pi))
  have heq : (fun epsilon : ℝ =>
      (2 / (Real.pi * epsilon ^ 2)) *
        Real.exp (-(m ^ 2) / (2 * epsilon ^ 2))) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun epsilon : ℝ =>
        (2 / Real.pi) *
          ((fun r : ℝ => r ^ 2 * Real.exp (-(m ^ 2 / 2) * r ^ 2))
            (epsilon⁻¹))) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hepsilon0 : epsilon ≠ 0 := ne_of_gt (show 0 < epsilon from hepsilon)
    field_simp [hepsilon0, Real.pi_ne_zero]
  simpa only [mul_zero] using hscaled.congr' heq.symm

/-- Pointwise kernel bound on a target-separated compact. -/
theorem midpointActualSourceKernel_le_of_target_half_gap
    {epsilon m : ℝ} (hepsilon : 0 < epsilon) (hm : 0 ≤ m)
    {x : ℝ × ℝ}
    (hgap : m / 2 ≤
      ‖ouContractedInterpolation Real.pi (epsilon ^ 2) (1 / 2 : ℝ) x -
        midpointFixedTarget‖) :
    midpointActualSourceKernel (epsilon ^ 2) x ≤
      (2 / (Real.pi * epsilon ^ 2)) *
        Real.exp (-(m ^ 2) / (2 * epsilon ^ 2)) := by
  rw [midpointActualSourceKernel_sq_eq hepsilon]
  have hpref : 0 ≤ 2 / (Real.pi * epsilon ^ 2) := by positivity
  apply mul_le_mul_of_nonneg_left _ hpref
  rw [Real.exp_le_exp]
  have hnormSq := productNormSq_le_radiusSquared
    (ouContractedInterpolation Real.pi (epsilon ^ 2) (1 / 2 : ℝ) x -
      midpointFixedTarget)
  have hsq : m ^ 2 / 4 ≤
      radiusSquared
        (ouContractedInterpolation Real.pi (epsilon ^ 2) (1 / 2 : ℝ) x -
          midpointFixedTarget) := by
    nlinarith [sq_nonneg
      (‖ouContractedInterpolation Real.pi (epsilon ^ 2) (1 / 2 : ℝ) x -
        midpointFixedTarget‖ - m / 2)]
  have hepsilonSq : 0 < epsilon ^ 2 := sq_pos_of_pos hepsilon
  rw [show -(m ^ 2) / (2 * epsilon ^ 2) =
      (-(m ^ 2) / 2) / epsilon ^ 2 by
    field_simp [ne_of_gt hepsilonSq]]
  exact (div_le_div_iff_of_pos_right hepsilonSq).2 (by nlinarith)

/-- Every fixed compact set avoiding the actual midpoint target fiber has
vanishing genuine unscaled scalar likelihood. -/
theorem compactTargetSeparatedSourceIntegral_tendsto_zero
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKne : K.Nonempty)
    (havoid : ∀ x ∈ K,
      straightInterpolation Real.pi (1 / 2 : ℝ) x ≠ midpointFixedTarget) :
    Tendsto
      (fun epsilon : ℝ =>
        ∫ x in K, midpointActualSourceKernel (epsilon ^ 2) x
          ∂standardGaussianMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨m, hm, hmK⟩ :=
    exists_pos_le_midpointTargetGap_on_compact hK hKne havoid
  obtain ⟨B, hB, hBK⟩ := hK.isBounded.exists_pos_norm_le
  have hscaleT : Tendsto (fun epsilon : ℝ => epsilon ^ 2 * B)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt (fun epsilon : ℝ => epsilon ^ 2 * B) 0 := by
      fun_prop
    simpa using hcont.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)
  have hscale : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      epsilon ^ 2 * B ≤ m :=
    (hscaleT.eventually (Iio_mem_nhds hm)).mono fun _ h => h.le
  have hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ ∫ x in K, midpointActualSourceKernel (epsilon ^ 2) x
        ∂standardGaussianMeasure := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact integral_nonneg_of_ae
      (Filter.Eventually.of_forall fun x =>
        additiveGaussianKernelReal_nonneg
          (ouPosteriorVariance_pos
            (sq_pos_of_pos (show 0 < epsilon from hepsilon)) (by norm_num))
          _ _)
  let envelope : ℝ → ℝ := fun epsilon =>
    (2 / (Real.pi * epsilon ^ 2)) *
      Real.exp (-(m ^ 2) / (2 * epsilon ^ 2))
  have henvelope : Tendsto envelope (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    midpointCompactGapEnvelope_tendsto_zero hm
  have hupper : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x in K, midpointActualSourceKernel (epsilon ^ 2) x
          ∂standardGaussianMeasure) ≤ envelope epsilon := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num), hscale]
      with epsilon hepsilon hscaleE
    have hc : 0 < epsilon ^ 2 := sq_pos_of_pos hepsilon.1
    have hInt := integrable_midpointActualSourceKernel hc
    have hconst : IntegrableOn (fun _ : ℝ × ℝ => envelope epsilon) K
        standardGaussianMeasure := integrableOn_const
    have hmono : (∫ x in K, midpointActualSourceKernel (epsilon ^ 2) x
          ∂standardGaussianMeasure) ≤
        ∫ _x in K, envelope epsilon ∂standardGaussianMeasure := by
      apply setIntegral_mono_on hInt.integrableOn hconst
        hK.isClosed.measurableSet
      intro x hx
      exact midpointActualSourceKernel_le_of_target_half_gap hepsilon.1 hm.le
        (midpoint_target_half_gap hepsilon (hBK x hx) (hmK x hx) hscaleE)
    have hmassENN : standardGaussianMeasure K ≤ 1 := by
      calc
        standardGaussianMeasure K ≤ standardGaussianMeasure Set.univ :=
          measure_mono (subset_univ K)
        _ = 1 := measure_univ
    have hmass : (standardGaussianMeasure K).toReal ≤ 1 := by
      have := ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) hmassENN
      simpa using this
    have henv0 : 0 ≤ envelope epsilon := by
      dsimp [envelope]
      positivity
    calc
      (∫ x in K, midpointActualSourceKernel (epsilon ^ 2) x
          ∂standardGaussianMeasure) ≤
          ∫ _x in K, envelope epsilon ∂standardGaussianMeasure := hmono
      _ = envelope epsilon * (standardGaussianMeasure K).toReal := by
        rw [setIntegral_const]
        simp [Measure.real, mul_comm]
      _ ≤ envelope epsilon * 1 := mul_le_mul_of_nonneg_left hmass henv0
      _ = envelope epsilon := by ring
  exact squeeze_zero' hnonneg hupper henvelope

/-- The same fixed-compact suppression for the true vector numerator.  The
response is not replaced by a proxy: compactness supplies its finite bound,
while the target gap beats the full `epsilon⁻²` likelihood height. -/
theorem compactTargetSeparatedSourceNumerator_tendsto_zero
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKne : K.Nonempty)
    (havoid : ∀ x ∈ K,
      straightInterpolation Real.pi (1 / 2 : ℝ) x ≠ midpointFixedTarget) :
    Tendsto
      (fun epsilon : ℝ =>
        ∫ x in K, midpointActualSourceNumeratorIntegrand (epsilon ^ 2) x
          ∂standardGaussianMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨m, hm, hmK⟩ :=
    exists_pos_le_midpointTargetGap_on_compact hK hKne havoid
  obtain ⟨B, hB, hBK⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn
    continuous_midpointConditionalResponse.continuousOn
  let C : ℝ := max C0 0
  have hC : 0 ≤ C := le_max_right _ _
  have hresponse : ∀ x ∈ K, ‖midpointConditionalResponse x‖ ≤ C := by
    intro x hx
    exact (hC0 x hx).trans (le_max_left _ _)
  have hscaleT : Tendsto (fun epsilon : ℝ => epsilon ^ 2 * B)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt (fun epsilon : ℝ => epsilon ^ 2 * B) 0 := by
      fun_prop
    simpa using hcont.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)
  have hscale : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      epsilon ^ 2 * B ≤ m :=
    (hscaleT.eventually (Iio_mem_nhds hm)).mono fun _ h => h.le
  let envelope : ℝ → ℝ := fun epsilon =>
    (2 / (Real.pi * epsilon ^ 2)) *
      Real.exp (-(m ^ 2) / (2 * epsilon ^ 2))
  have henvelope : Tendsto envelope (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    midpointCompactGapEnvelope_tendsto_zero hm
  have hscaledEnvelope : Tendsto (fun epsilon => C * envelope epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using henvelope.const_mul C
  have hnormUpper : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ‖∫ x in K, midpointActualSourceNumeratorIntegrand (epsilon ^ 2) x
          ∂standardGaussianMeasure‖ ≤ C * envelope epsilon := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num), hscale]
      with epsilon hepsilon hscaleE
    have henv0 : 0 ≤ envelope epsilon := by
      dsimp [envelope]
      positivity
    have hconst : IntegrableOn (fun _ : ℝ × ℝ => C * envelope epsilon) K
        standardGaussianMeasure := integrableOn_const
    have hnormIntegral :
        ‖∫ x in K, midpointActualSourceNumeratorIntegrand (epsilon ^ 2) x
            ∂standardGaussianMeasure‖ ≤
          ∫ _x in K, C * envelope epsilon ∂standardGaussianMeasure := by
      apply norm_integral_le_of_norm_le hconst
      filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
      unfold midpointActualSourceNumeratorIntegrand
      rw [norm_smul, Real.norm_eq_abs]
      have hkernel0 : 0 ≤ midpointActualSourceKernel (epsilon ^ 2) x := by
        unfold midpointActualSourceKernel
        exact additiveGaussianKernelReal_nonneg
          (ouPosteriorVariance_pos (sq_pos_of_pos hepsilon.1) (by norm_num))
          _ _
      rw [abs_of_nonneg hkernel0]
      have hkernel := midpointActualSourceKernel_le_of_target_half_gap
        hepsilon.1 hm.le
        (midpoint_target_half_gap hepsilon (hBK x hx) (hmK x hx) hscaleE)
      calc
        midpointActualSourceKernel (epsilon ^ 2) x *
            ‖midpointConditionalResponse x‖ ≤
            envelope epsilon * C :=
          mul_le_mul hkernel (hresponse x hx) (norm_nonneg _) henv0
        _ = C * envelope epsilon := mul_comm _ _
    have hmassENN : standardGaussianMeasure K ≤ 1 := by
      calc
        standardGaussianMeasure K ≤ standardGaussianMeasure Set.univ :=
          measure_mono (subset_univ K)
        _ = 1 := measure_univ
    have hmass : (standardGaussianMeasure K).toReal ≤ 1 := by
      have := ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) hmassENN
      simpa using this
    calc
      ‖∫ x in K, midpointActualSourceNumeratorIntegrand (epsilon ^ 2) x
          ∂standardGaussianMeasure‖ ≤
          ∫ _x in K, C * envelope epsilon ∂standardGaussianMeasure :=
        hnormIntegral
      _ = (C * envelope epsilon) *
          (standardGaussianMeasure K).toReal := by
        rw [setIntegral_const]
        simp [Measure.real, mul_comm]
      _ ≤ (C * envelope epsilon) * 1 :=
        mul_le_mul_of_nonneg_left hmass (mul_nonneg hC henv0)
      _ = C * envelope epsilon := by ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    hnormUpper hscaledEnvelope

end

end VPSP.RadialTwistMidpointTargetCompactGap

#print axioms VPSP.RadialTwistMidpointTargetCompactGap.exists_pos_le_midpointTargetGap_on_compact
#print axioms VPSP.RadialTwistMidpointTargetCompactGap.midpointActualSourceKernel_le_of_target_half_gap
#print axioms VPSP.RadialTwistMidpointTargetCompactGap.compactTargetSeparatedSourceIntegral_tendsto_zero
#print axioms VPSP.RadialTwistMidpointTargetCompactGap.compactTargetSeparatedSourceNumerator_tendsto_zero
