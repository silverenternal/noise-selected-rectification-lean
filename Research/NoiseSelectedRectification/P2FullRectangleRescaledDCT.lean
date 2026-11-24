import Research.NoiseSelectedRectification.P2ActualInverseNormalDCT
import Research.NoiseSelectedRectification.P2NSRSNormalGaussianIntegrability

namespace VPSP.P2FullRectangleRescaledDCT

open Filter Topology MeasureTheory Set Metric
open VPSP.P2NSRSNormalGaussianIntegrability

noncomputable section

variable {A T V : Type*}
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [MeasurableSpace T] [BorelSpace T]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def normalAffine (a0 : A) (epsilon : ℝ) (p : A × T) : A × T :=
  (a0 + epsilon • p.1, p.2)

def rescaledRectangle (a0 : A) (r : ℝ) (K : Set T) (epsilon : ℝ) : Set (A × T) :=
  normalAffine a0 epsilon ⁻¹' (closedBall a0 r ×ˢ K)

def rescaledRectangleIntegrand
    (a0 : A) (r : ℝ) (K : Set T) (R : A × T → V) (H : A × T → ℝ)
    (epsilon : ℝ) : A × T → ℝ :=
  (rescaledRectangle a0 r K epsilon).indicator (fun p =>
    H (normalAffine a0 epsilon p) *
      Real.exp (-‖R (normalAffine a0 epsilon p)‖ ^ 2 / (2 * epsilon ^ 2)))

theorem integrable_limit_and_tendsto_rescaledRectangleIntegral
    (a0 : A) {r : ℝ} (hr : 0 < r) (K : Set T) (hK : IsCompact K)
    (R : A × T → V) (H : A × T → ℝ)
    (hR : ∀ p ∈ closedBall a0 r ×ˢ K, DifferentiableAt ℝ R p)
    (hzero : ∀ t ∈ K, R (a0, t) = 0)
    (hprojection : ∀ p ∈ closedBall a0 r ×ˢ K, ‖p.1 - a0‖ ≤ ‖R p‖)
    (hH : ContinuousOn H (closedBall a0 r ×ˢ K)) :
    Integrable (fun p : A × T => K.indicator
      (fun t => H (a0, t) * Real.exp
        (-‖fderiv ℝ R (a0, t) (p.1, 0)‖ ^ 2 / 2)) p.2) volume ∧
    Tendsto (fun epsilon : ℝ => ∫ p : A × T,
      rescaledRectangleIntegrand a0 r K R H epsilon p)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : A × T, K.indicator
        (fun t => H (a0, t) * Real.exp
          (-‖fderiv ℝ R (a0, t) (p.1, 0)‖ ^ 2 / 2)) p.2)) := by
  let C := closedBall a0 r ×ˢ K
  have hC : IsCompact C := (isCompact_closedBall _ _).prod hK
  obtain ⟨B0, hB0⟩ := hC.exists_bound_of_continuousOn hH
  let B := max B0 0
  have hB : 0 ≤ B := le_max_right _ _
  let bound : A × T → ℝ := fun p =>
    (B * Real.exp (-‖p.1‖ ^ 2 / 2)) * K.indicator (fun _ => (1 : ℝ)) p.2
  have hbound : Integrable bound volume := by
    have hg : Integrable (fun a : A => Real.exp (-‖a‖ ^ 2 / 2)) volume := by
      convert integrable_realGaussian_norm (V := A) (show 0 < (1 / 2 : ℝ) by norm_num) using 1
      funext a
      congr 1
      ring
    have ht : Integrable (K.indicator (fun _ : T => (1 : ℝ))) volume := by
      apply (integrable_indicator_iff hK.measurableSet).mpr
      exact continuous_const.continuousOn.integrableOn_compact hK
    simpa only [bound, Measure.volume_eq_prod] using (hg.const_mul B).mul_prod ht
  have hP : ∀ epsilon : ℝ, Continuous (normalAffine a0 epsilon : A × T → A × T) := by
    intro epsilon
    change Continuous (fun p : A × T => (a0 + epsilon • p.1, p.2))
    exact (continuous_const.add (continuous_fst.const_smul epsilon)).prodMk continuous_snd
  have hD : ∀ epsilon : ℝ, MeasurableSet (rescaledRectangle a0 r K epsilon) :=
    fun epsilon => hC.measurableSet.preimage (hP epsilon).measurable
  have hmeas : ∀ epsilon : ℝ,
      AEStronglyMeasurable (rescaledRectangleIntegrand a0 r K R H epsilon) volume := by
    intro epsilon
    apply (aestronglyMeasurable_indicator_iff (hD epsilon)).mpr
    have hpC : MapsTo (normalAffine a0 epsilon) (rescaledRectangle a0 r K epsilon) C :=
      fun _ hp => hp
    have hrcont : ContinuousOn R C := fun p hp => (hR p hp).continuousAt.continuousWithinAt
    have hRp := hrcont.comp (hP epsilon).continuousOn hpC
    have hHp := hH.comp (hP epsilon).continuousOn hpC
    have hkernel : ContinuousOn (fun p => Real.exp
        (-‖R (normalAffine a0 epsilon p)‖ ^ 2 / (2 * epsilon ^ 2)))
        (rescaledRectangle a0 r K epsilon) :=
      Real.continuous_exp.comp_continuousOn ((hRp.norm.pow 2).neg.div_const _)
    exact (hHp.mul hkernel).aestronglyMeasurable (hD epsilon)
  have hpointbound : ∀ epsilon : ℝ, 0 < epsilon →
      ∀ p : A × T, ‖rescaledRectangleIntegrand a0 r K R H epsilon p‖ ≤ bound p := by
    intro epsilon hepsilon p
    have heps : 0 < epsilon := hepsilon
    by_cases hp : p ∈ rescaledRectangle a0 r K epsilon
    · have ht : p.2 ∈ K := hp.2
      have hn := hprojection (normalAffine a0 epsilon p) hp
      have hn' : epsilon * ‖p.1‖ ≤ ‖R (normalAffine a0 epsilon p)‖ := by
        simpa only [normalAffine, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos heps] using hn
      have hs := (sq_le_sq₀ (mul_nonneg hepsilon.le (norm_nonneg _)) (norm_nonneg _)).mpr hn'
      have hd := div_le_div_of_nonneg_right hs (show 0 ≤ 2 * epsilon ^ 2 by positivity)
      have hcancel : (epsilon * ‖p.1‖) ^ 2 / (2 * epsilon ^ 2) = ‖p.1‖ ^ 2 / 2 := by
        field_simp [heps.ne']
      rw [hcancel] at hd
      have hk : Real.exp (-‖R (normalAffine a0 epsilon p)‖ ^ 2 / (2 * epsilon ^ 2)) ≤
          Real.exp (-‖p.1‖ ^ 2 / 2) := by
        apply Real.exp_le_exp.mpr
        simpa only [neg_div] using neg_le_neg hd
      rw [rescaledRectangleIntegrand, indicator_of_mem hp, norm_mul,
        Real.norm_eq_abs (Real.exp _), abs_of_nonneg (Real.exp_nonneg _)]
      have hHbound : ‖H (normalAffine a0 epsilon p)‖ ≤ B :=
        (hB0 _ hp).trans (le_max_left _ _)
      simpa only [bound, indicator_of_mem ht, mul_one] using
        mul_le_mul hHbound hk (Real.exp_nonneg _) hB
    · rw [rescaledRectangleIntegrand, indicator_of_notMem hp, norm_zero]
      dsimp [bound]
      exact mul_nonneg (mul_nonneg hB (Real.exp_nonneg _))
        (indicator_nonneg (fun _ _ => zero_le_one) _)
  have hid : Tendsto (fun epsilon : ℝ => epsilon) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : ∀ᵐ p : A × T,
      Tendsto (fun epsilon : ℝ => rescaledRectangleIntegrand a0 r K R H epsilon p)
        (𝓝[>] (0 : ℝ)) (𝓝 (K.indicator (fun t => H (a0, t) * Real.exp
          (-‖fderiv ℝ R (a0, t) (p.1, 0)‖ ^ 2 / 2)) p.2)) := by
    apply ae_of_all
    intro p
    by_cases ht : p.2 ∈ K
    · have hb : (a0, p.2) ∈ C := ⟨mem_closedBall_self hr.le, ht⟩
      have hpath : Tendsto (fun epsilon : ℝ => normalAffine a0 epsilon p)
          (𝓝[>] (0 : ℝ)) (𝓝 (a0, p.2)) := by
        simpa only [normalAffine, zero_smul, add_zero] using
          ((tendsto_const_nhds.add (hid.smul_const p.1)) :
            Tendsto (fun epsilon : ℝ => a0 + epsilon • p.1) (𝓝[>] (0 : ℝ))
              (𝓝 (a0 + (0 : ℝ) • p.1))).prodMk_nhds
            (tendsto_const_nhds : Tendsto (fun _ : ℝ => p.2) (𝓝[>] (0 : ℝ)) (𝓝 p.2))
      have hnormal : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
          a0 + epsilon • p.1 ∈ closedBall a0 r := by
        exact (continuous_fst.tendsto (a0, p.2) |>.comp hpath).eventually
          (closedBall_mem_nhds a0 hr)
      have hmem : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), p ∈ rescaledRectangle a0 r K epsilon := by
        filter_upwards [hnormal] with epsilon hepsilon
        exact ⟨hepsilon, ht⟩
      have hweight : Tendsto (fun epsilon : ℝ => H (normalAffine a0 epsilon p))
          (𝓝[>] (0 : ℝ)) (𝓝 (H (a0, p.2))) :=
        (hH (a0, p.2) hb).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hpath, hmem⟩)
      have hderiv := (hR (a0, p.2) hb).hasFDerivAt
      have hlarge := hderiv.lim_real (p.1, 0)
      have hres : Tendsto (fun epsilon : ℝ => epsilon⁻¹ • R (normalAffine a0 epsilon p))
          (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ R (a0, p.2) (p.1, 0))) := by
        have hh := hlarge.comp (tendsto_inv_nhdsGT_zero :
          Tendsto (fun epsilon : ℝ => epsilon⁻¹) (𝓝[>] (0 : ℝ)) atTop)
        simpa [Function.comp_def, normalAffine, hzero _ ht] using hh
      have hk := Real.continuous_exp.tendsto _ |>.comp
        (((hres.norm.pow 2).neg.div_const 2))
      have hall := hweight.mul hk
      rw [indicator_of_mem ht]
      apply hall.congr'
      filter_upwards [hmem, self_mem_nhdsWithin] with epsilon hepsilon hepspos
      rw [rescaledRectangleIntegrand, indicator_of_mem hepsilon]
      have heps : 0 < epsilon := hepspos
      have heq : Real.exp (-‖epsilon⁻¹ • R (normalAffine a0 epsilon p)‖ ^ 2 / 2) =
          Real.exp (-‖R (normalAffine a0 epsilon p)‖ ^ 2 / (2 * epsilon ^ 2)) := by
        congr 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr heps)]
        field_simp [heps.ne']
      exact congrArg (fun z => H (normalAffine a0 epsilon p) * z) heq
    · have hz : ∀ epsilon : ℝ, rescaledRectangleIntegrand a0 r K R H epsilon p = 0 := by
        intro epsilon
        apply indicator_of_notMem
        exact fun hp => ht hp.2
      simpa only [hz, indicator_of_notMem ht] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0))
  have hdom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ p : A × T, ‖rescaledRectangleIntegrand a0 r K R H epsilon p‖ ≤ bound p := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact ae_of_all _ (hpointbound epsilon hepsilon)
  refine ⟨?_, tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall hmeas) hdom hbound hlim⟩
  apply hbound.mono' (aestronglyMeasurable_of_tendsto_ae _ hmeas hlim)
  filter_upwards [hlim] with p hp
  apply le_of_tendsto hp.norm
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  exact hpointbound epsilon hepsilon p


theorem tendsto_rescaledRectangleIntegral
    (a0 : A) {r : ℝ} (hr : 0 < r) (K : Set T) (hK : IsCompact K)
    (R : A × T → V) (H : A × T → ℝ)
    (hR : ∀ p ∈ closedBall a0 r ×ˢ K, DifferentiableAt ℝ R p)
    (hzero : ∀ t ∈ K, R (a0, t) = 0)
    (hprojection : ∀ p ∈ closedBall a0 r ×ˢ K, ‖p.1 - a0‖ ≤ ‖R p‖)
    (hH : ContinuousOn H (closedBall a0 r ×ˢ K)) :
    Tendsto (fun epsilon : ℝ => ∫ p : A × T,
      rescaledRectangleIntegrand a0 r K R H epsilon p)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : A × T, K.indicator
        (fun t => H (a0, t) * Real.exp
          (-‖fderiv ℝ R (a0, t) (p.1, 0)‖ ^ 2 / 2)) p.2)) := by
  exact (integrable_limit_and_tendsto_rescaledRectangleIntegral
    a0 hr K hK R H hR hzero hprojection hH).2

end
end VPSP.P2FullRectangleRescaledDCT

#print axioms VPSP.P2FullRectangleRescaledDCT.tendsto_rescaledRectangleIntegral

#print axioms VPSP.P2FullRectangleRescaledDCT.integrable_limit_and_tendsto_rescaledRectangleIntegral
