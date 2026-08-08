import Research.NoiseSelectedRectification.RadialTwistCM4UniformConditionalMoment
import Research.NoiseSelectedRectification.RadialTwistPosteriorCharacteristicGronwall
import Research.NoiseSelectedRectification.RadialTwistPosteriorLocalRestartCharacteristic
import Research.NoiseSelectedRectification.RadialTwistPosteriorCharacteristicUniqueness

/-!
# Maximal-time interface for posterior characteristics

This file defines the genuine extendable-time set using actual ODE segments.
It proves the order-theoretic continuation contradiction separately from the
analytic tasks needed to instantiate it.  No global solution is assumed.
-/

namespace VPSP.RadialTwistPosteriorMaximalContinuation

open Set MeasureTheory Filter
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorVelocityParameterContinuity
open VPSP.RadialTwistPosteriorVelocityGrowth
open VPSP.RadialTwistCM4UniformConditionalMoment
open VPSP.RadialTwistPosteriorCharacteristicGronwall
open VPSP.RadialTwistPosteriorLocalRestartCharacteristic
open VPSP.RadialTwistPosteriorVelocityCompactCylinder

noncomputable section

/-- A genuine forward segment of the actual posterior ODE from time zero. -/
structure ForwardPosteriorSegment
    (kappa c : ℝ) (z0 : ℝ × ℝ) (s : ℝ) where
  curve : ℝ → ℝ × ℝ
  initial : curve 0 = z0
  continuousOn : ContinuousOn curve (Icc (0 : ℝ) s)
  hasDerivWithinAt : ∀ t ∈ Ico (0 : ℝ) s,
    HasDerivWithinAt curve (posteriorVelocity kappa c t (curve t)) (Ici t) t

/-- Every derivative-form segment satisfies the integral equation.  This is
the stable representation used for the later Arzelà--Ascoli limit passage. -/
theorem ForwardPosteriorSegment.integralEquation
    {kappa c s : ℝ} {z0 : ℝ × ℝ}
    (hc : 0 < c) (hs1 : s < 1)
    (seg : ForwardPosteriorSegment kappa c z0 s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) s) :
    seg.curve t = z0 +
      ∫ u in (0 : ℝ)..t, posteriorVelocity kappa c u (seg.curve u) := by
  have hcont : ContinuousOn seg.curve (Icc (0 : ℝ) t) :=
    seg.continuousOn.mono (Icc_subset_Icc_right ht.2)
  have hvelCont : ContinuousOn
      (fun u => posteriorVelocity kappa c u (seg.curve u)) (Icc (0 : ℝ) t) := by
    intro u hu
    have huSeg : u ∈ Icc (0 : ℝ) s := ⟨hu.1, hu.2.trans ht.2⟩
    have hjoint := parameterizedPosteriorVelocity_continuousAt
      (κ := kappa) (p := (c, (u, seg.curve u))) hc (huSeg.2.trans_lt hs1)
    have hparameter : ContinuousWithinAt
        (fun r : ℝ => ((c, (r, seg.curve r)) : PosteriorParameter))
        (Icc (0 : ℝ) t) u := by
      exact continuousWithinAt_const.prodMk
        (continuousWithinAt_id.prodMk (hcont u hu))
    simpa [Function.comp_def, parameterizedPosteriorVelocity] using
      (ContinuousAt.comp_continuousWithinAt
        (f := fun r : ℝ => ((c, (r, seg.curve r)) : PosteriorParameter))
        hjoint hparameter)
  have hint : IntervalIntegrable
      (fun u => posteriorVelocity kappa c u (seg.curve u)) volume 0 t := by
    have hvelU : ContinuousOn
        (fun u => posteriorVelocity kappa c u (seg.curve u)) (uIcc 0 t) := by
      rwa [uIcc_of_le ht.1]
    exact hvelU.intervalIntegrable
  have hfund :
      (∫ u in (0 : ℝ)..t, posteriorVelocity kappa c u (seg.curve u)) =
        seg.curve t - seg.curve 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcont
    · intro u hu
      exact (seg.hasDerivWithinAt u
        ⟨hu.1.le, hu.2.trans_le ht.2⟩).mono Ioi_subset_Ici_self
    · exact hint
  rw [hfund, seg.initial]
  abel

def posteriorExtendableTimes
    (kappa c T : ℝ) (z0 : ℝ × ℝ) : Set ℝ :=
  {s | s ∈ Icc (0 : ℝ) T ∧ Nonempty (ForwardPosteriorSegment kappa c z0 s)}

theorem zero_mem_posteriorExtendableTimes
    {kappa c T : ℝ} (hT0 : 0 ≤ T) (z0 : ℝ × ℝ) :
    0 ∈ posteriorExtendableTimes kappa c T z0 := by
  refine ⟨⟨le_rfl, hT0⟩, ⟨{
    curve := fun _ => z0
    initial := rfl
    continuousOn := continuousOn_const
    hasDerivWithinAt := ?_ }⟩⟩
  intro t ht
  exact (not_lt_of_ge ht.1 ht.2).elim

theorem posteriorExtendableTimes_bddAbove
    (kappa c T : ℝ) (z0 : ℝ × ℝ) :
    BddAbove (posteriorExtendableTimes kappa c T z0) := by
  refine ⟨T, ?_⟩
  intro s hs
  exact hs.1.2

theorem posteriorExtendableTimes_lower
    {kappa c T : ℝ} {z0 : ℝ × ℝ} {s r : ℝ}
    (hs : s ∈ posteriorExtendableTimes kappa c T z0)
    (hr0 : 0 ≤ r) (hrs : r ≤ s) :
    r ∈ posteriorExtendableTimes kappa c T z0 := by
  rcases hs with ⟨hsT, ⟨seg⟩⟩
  refine ⟨⟨hr0, hrs.trans hsT.2⟩, ⟨{
    curve := seg.curve
    initial := seg.initial
    continuousOn := seg.continuousOn.mono ?_
    hasDerivWithinAt := ?_ }⟩⟩
  · exact Icc_subset_Icc_right hrs
  · intro t ht
    exact seg.hasDerivWithinAt t ⟨ht.1, ht.2.trans_le hrs⟩

/-- Shift a restart curve back to physical time. -/
def shiftedRestartCurve (s : ℝ) (β : ℝ → ℝ × ℝ) : ℝ → ℝ × ℝ :=
  fun t => β (t - s)

/-- Concatenate an old segment and a restart curve.  The old branch owns the
join point; the restart initial-value identity makes the choice immaterial. -/
def appendRestartCurve (s : ℝ) (old β : ℝ → ℝ × ℝ) : ℝ → ℝ × ℝ :=
  fun t => if t ≤ s then old t else β (t - s)

theorem shiftedRestartCurve_hasDerivWithinAt_Ici
    {kappa c s tau : ℝ} {β : ℝ → ℝ × ℝ}
    (htau : 0 < tau)
    (hβ : ∀ u ∈ Icc (0 : ℝ) tau,
      HasDerivWithinAt β
        (posteriorVelocity kappa c (s + u) (β u)) (Icc (0 : ℝ) tau) u)
    {t : ℝ} (hst : s ≤ t) (htr : t < s + tau) :
    HasDerivWithinAt (shiftedRestartCurve s β)
      (posteriorVelocity kappa c t (shiftedRestartCurve s β t)) (Ici t) t := by
  let u := t - s
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have huTau : u < tau := by dsimp [u]; linarith
  have hlocal := hβ u ⟨hu0, huTau.le⟩
  have hβIci : HasDerivWithinAt β
      (posteriorVelocity kappa c (s + u) (β u)) (Ici u) u := by
    by_cases huEq : u = 0
    · rw [huEq] at hlocal ⊢
      apply hlocal.congr_set
      filter_upwards [Iio_mem_nhds htau] with v hv
      apply propext
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, hv.le⟩
    · have huPos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm huEq)
      exact (hlocal.hasDerivAt (Icc_mem_nhds huPos huTau)).hasDerivWithinAt
  have hshift : HasDerivWithinAt (fun x : ℝ => x - s) 1 (Ici t) t :=
    ((hasDerivAt_id t).sub_const s).hasDerivWithinAt
  have hmaps : MapsTo (fun x : ℝ => x - s) (Ici t) (Ici u) := by
    intro x hx
    exact sub_le_sub_right hx s
  have hcomp := hβIci.scomp t hshift hmaps
  change HasDerivWithinAt (β ∘ fun x : ℝ => x - s)
    (posteriorVelocity kappa c t (β (t - s))) (Ici t) t
  simpa [u] using hcomp

theorem appendRestartCurve_hasDerivWithinAt
    {kappa c s tau : ℝ} {old β : ℝ → ℝ × ℝ}
    (hjoin : β 0 = old s)
    (hold : ∀ t ∈ Ico (0 : ℝ) s,
      HasDerivWithinAt old (posteriorVelocity kappa c t (old t)) (Ici t) t)
    (htau : 0 < tau)
    (hβ : ∀ u ∈ Icc (0 : ℝ) tau,
      HasDerivWithinAt β
        (posteriorVelocity kappa c (s + u) (β u)) (Icc (0 : ℝ) tau) u) :
    ∀ t ∈ Ico (0 : ℝ) (s + tau),
      HasDerivWithinAt (appendRestartCurve s old β)
        (posteriorVelocity kappa c t (appendRestartCurve s old β t)) (Ici t) t := by
  intro t ht
  by_cases hts : t < s
  · have hbase := hold t ⟨ht.1, hts⟩
    have hIio : Iio s ∈ nhdsWithin t (Ici t) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hts)
    have heq : appendRestartCurve s old β =ᶠ[nhdsWithin t (Ici t)] old := by
      filter_upwards [self_mem_nhdsWithin, hIio] with x hxIci hxs
      rw [appendRestartCurve, if_pos hxs.le]
    have heqt : appendRestartCurve s old β t = old t := by
      simp [appendRestartCurve, hts.le]
    simpa only [heqt] using hbase.congr_of_eventuallyEq heq heqt
  · have hst : s ≤ t := le_of_not_gt hts
    have hbase := shiftedRestartCurve_hasDerivWithinAt_Ici
      htau hβ hst ht.2
    have heq : appendRestartCurve s old β =ᶠ[nhdsWithin t (Ici t)]
        shiftedRestartCurve s β := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      by_cases hxs : x ≤ s
      · have hxt : t ≤ x := hx
        have : x = s := le_antisymm hxs (hst.trans hxt)
        subst x
        simp [appendRestartCurve, shiftedRestartCurve, hjoin]
      · simp [appendRestartCurve, shiftedRestartCurve, hxs]
    have heqt : appendRestartCurve s old β t = shiftedRestartCurve s β t := by
      by_cases hEq : t = s
      · subst t
        simp [appendRestartCurve, shiftedRestartCurve, hjoin]
      · have : ¬ t ≤ s := fun h => hEq (le_antisymm h hst)
        simp [appendRestartCurve, shiftedRestartCurve, this]
    simpa only [heqt] using hbase.congr_of_eventuallyEq heq heqt

theorem appendRestartCurve_continuousOn
    {s tau : ℝ} {old β : ℝ → ℝ × ℝ}
    (hjoin : β 0 = old s)
    (hold : ContinuousOn old (Icc (0 : ℝ) s))
    (hβ : ContinuousOn β (Icc (0 : ℝ) tau)) :
    ContinuousOn (appendRestartCurve s old β) (Icc (0 : ℝ) (s + tau)) := by
  let g := shiftedRestartCurve s β
  have hg : ContinuousOn g (Icc s (s + tau)) := by
    intro t ht
    have hu : t - s ∈ Icc (0 : ℝ) tau := by constructor <;> linarith [ht.1, ht.2]
    have hinner : ContinuousWithinAt (fun x : ℝ => x - s) (Icc s (s + tau)) t :=
      continuousAt_id.sub continuousAt_const |>.continuousWithinAt
    have hcomp := (hβ (t - s) hu).comp (x := t) hinner (by
      intro x hx
      constructor <;> linarith [hx.1, hx.2])
    change ContinuousWithinAt (fun x : ℝ => β (x - s)) (Icc s (s + tau)) t
    exact hcomp
  have hp : ∀ t ∈ Icc (0 : ℝ) (s + tau) ∩ frontier {x : ℝ | x ≤ s},
      old t = g t := by
    intro t ht
    have hfront : t = s := by
      have hmem : t ∈ frontier (Iic s) := by
        simpa only [Iic] using ht.2
      exact (mem_singleton_iff.mp (frontier_Iic_subset s hmem))
    subst t
    simpa [g, shiftedRestartCurve] using hjoin.symm
  apply ContinuousOn.if (p := fun x : ℝ => x ≤ s) hp
  · exact hold.mono (by
      intro t ht
      have hle : t ≤ s := by
        have hmem : t ∈ closure (Iic s) := by
          simpa only [Iic] using ht.2
        simpa only [closure_Iic, mem_Iic] using hmem
      exact ⟨ht.1.1, hle⟩)
  · exact hg.mono (by
      intro t ht
      have hge : s ≤ t := by
        simpa only [show {x : ℝ | ¬ x ≤ s} = Ioi s by ext x; simp,
          closure_Ioi, mem_Ici] using ht.2
      exact ⟨hge, ht.1.2⟩)

/-- **CM5 strict-extension gate.**  Every actual segment ending before a
fixed preterminal horizon admits a genuinely longer actual segment.  The
proof uses CM4 for the Grönwall ball and restarts Picard at the true endpoint;
no global solution or extension conclusion is assumed. -/
theorem posteriorExtendableTimes_strict_extension
    {kappa c T : ℝ} {z0 : ℝ × ℝ}
    (hkappa : 0 < kappa) (hc : 0 < c) (hc1 : c < 1)
    (hT0 : 0 ≤ T) (hT1 : T < 1) :
    ∀ s ∈ posteriorExtendableTimes kappa c T z0, s < T →
      ∃ r ∈ posteriorExtendableTimes kappa c T z0, s < r := by
  intro s hs hsT
  rcases hs with ⟨hsIcc, ⟨seg⟩⟩
  have hs0 : 0 ≤ s := hsIcc.1
  have hs1 : s < 1 := hsT.trans hT1
  obtain ⟨A, B, hA, hB, hcond⟩ :=
    exists_compact_preterminal_linear_posteriorConditionalFirstMoment_bound
      hkappa hc le_rfl hc1 hT0 hT1
  have hcondS : ∀ t ∈ Icc (0 : ℝ) s, ∀ z : ℝ × ℝ,
      posteriorConditionalFirstMoment kappa c t z ≤ A + B * ‖z‖ := by
    intro t ht z
    exact hcond c t z le_rfl le_rfl ht.1 (ht.2.trans hsIcc.2)
  let radius := gronwallBound ‖z0‖
    ((1 - s)⁻¹ * (2 * B + 1)) (2 * (1 - s)⁻¹ * A) s
  have hsegRadius : ∀ t ∈ Icc (0 : ℝ) s, ‖seg.curve t‖ ≤ radius := by
    intro t ht
    simpa [radius, seg.initial] using
      norm_actual_posterior_characteristic_le_terminal_radius
        hc hs1 hA hB hcondS seg.continuousOn seg.hasDerivWithinAt t ht
  have hendpoint : ‖seg.curve s‖ < radius + 1 :=
    (hsegRadius s ⟨hs0, le_rfl⟩).trans_lt (lt_add_one radius)
  obtain ⟨tau, htau, htauGap, β, hβ0, hβderiv⟩ :=
    exists_actual_posterior_local_restart_characteristic
      hc hc1.le hs0 hsT hT1 hendpoint
  let r := s + tau
  have hsr : s < r := by dsimp [r]; linarith
  have hrT : r ≤ T := by dsimp [r]; linarith
  have hβcont : ContinuousOn β (Icc (0 : ℝ) tau) := by
    intro u hu
    exact (hβderiv u hu).continuousWithinAt
  let joined := appendRestartCurve s seg.curve β
  have hjoined0 : joined 0 = z0 := by
    dsimp [joined, appendRestartCurve]
    rw [if_pos hs0]
    exact seg.initial
  have hjoinedCont : ContinuousOn joined (Icc (0 : ℝ) r) := by
    simpa [joined, r] using
      appendRestartCurve_continuousOn hβ0 seg.continuousOn hβcont
  have hjoinedDeriv : ∀ t ∈ Ico (0 : ℝ) r,
      HasDerivWithinAt joined
        (posteriorVelocity kappa c t (joined t)) (Ici t) t := by
    simpa [joined, r] using
      appendRestartCurve_hasDerivWithinAt
        (kappa := kappa) (c := c) hβ0 seg.hasDerivWithinAt htau hβderiv
  refine ⟨r, ⟨⟨hs0.trans hsr.le, hrT⟩, ⟨{
    curve := joined
    initial := hjoined0
    continuousOn := hjoinedCont
    hasDerivWithinAt := hjoinedDeriv }⟩⟩, hsr⟩

/-- Uniform compactness package for *all* actual segments ending before one
fixed preterminal horizon.  The ball and field bound are chosen before the
segment and its terminal time.  This is the quantitative input for the CM5
closedness argument (either endpoint-Cauchy patching or Arzelà--Ascoli). -/
theorem exists_uniform_segment_ball_and_velocity_bound
    {kappa c T : ℝ} {z0 : ℝ × ℝ}
    (hkappa : 0 < kappa) (hc : 0 < c) (hc1 : c < 1)
    (hT0 : 0 ≤ T) (hT1 : T < 1) :
    ∃ R M : ℝ, 0 ≤ R ∧ 0 ≤ M ∧
      ∀ (s : ℝ) (seg : ForwardPosteriorSegment kappa c z0 s),
        0 ≤ s → s ≤ T →
        (∀ t ∈ Icc (0 : ℝ) s, ‖seg.curve t‖ ≤ R) ∧
        (∀ t ∈ Icc (0 : ℝ) s,
          ‖posteriorVelocity kappa c t (seg.curve t)‖ ≤ M) := by
  obtain ⟨A, B, hA, hB, hcond⟩ :=
    exists_compact_preterminal_linear_posteriorConditionalFirstMoment_bound
      hkappa hc le_rfl hc1 hT0 hT1
  let K := (1 - T)⁻¹ * (2 * B + 1)
  let E := 2 * (1 - T)⁻¹ * A
  let R := gronwallBound ‖z0‖ K E T
  have hInv : 0 ≤ (1 - T)⁻¹ := (inv_pos.mpr (sub_pos.mpr hT1)).le
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hR : 0 ≤ R := by
    have hmono := gronwallBound_mono (norm_nonneg z0) hE hK hT0
    rw [gronwallBound_x0] at hmono
    exact (norm_nonneg z0).trans hmono
  obtain ⟨m, hm, hfield, _⟩ :=
    exists_floor_actual_posteriorVelocity_bounds
      (κ := kappa) (c₀ := c) (c₁ := c)
      hc le_rfl hc1.le hT0 hT1 hR
  let M : ℝ := ((compactNumeratorNormNNReal c T R / m : NNReal) : ℝ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨R, M, hR, hM, ?_⟩
  intro s seg hs0 hsT
  have hs1 : s < 1 := hsT.trans_lt hT1
  have hcondS : ∀ t ∈ Icc (0 : ℝ) s, ∀ z : ℝ × ℝ,
      posteriorConditionalFirstMoment kappa c t z ≤ A + B * ‖z‖ := by
    intro t ht z
    exact hcond c t z le_rfl le_rfl ht.1 (ht.2.trans hsT)
  have hgrowth : ∀ t ∈ Ico (0 : ℝ) s,
      ‖posteriorVelocity kappa c t (seg.curve t)‖ ≤
        K * ‖seg.curve t‖ + E := by
    intro t ht
    have htT : t ∈ Icc (0 : ℝ) T := ⟨ht.1, ht.2.le.trans hsT⟩
    have hraw :=
      norm_posteriorVelocity_le_preterminal_linear_of_conditionalFirstMoment
        (κ := kappa) hc hT1 hA hB
        (fun u hu z => hcond c u z le_rfl le_rfl hu.1 hu.2)
        htT (seg.curve t)
    simpa [K, E, add_comm] using hraw
  have hgronwall := norm_le_gronwallBound_of_norm_deriv_right_le
    seg.continuousOn seg.hasDerivWithinAt (le_refl ‖seg.curve 0‖) hgrowth
  have hmono := gronwallBound_mono (norm_nonneg z0) hE hK
  have hrange : ∀ t ∈ Icc (0 : ℝ) s, ‖seg.curve t‖ ≤ R := by
    intro t ht
    have hlocal := hgronwall t ht
    rw [seg.initial] at hlocal
    exact hlocal.trans (by simpa using hmono (ht.2.trans hsT))
  refine ⟨hrange, ?_⟩
  intro t ht
  simpa [M] using hfield c ⟨le_rfl, le_rfl⟩ t ⟨ht.1, ht.2.trans hsT⟩
    (seg.curve t) (by simpa [Metric.mem_closedBall, dist_zero_right] using hrange t ht)

/-- Actual forward segments from the same initial state are compatible on
their full common time interval.  CM4 and Grönwall provide the common ball;
the existing compact-cylinder Lipschitz theorem then supplies uniqueness. -/
theorem ForwardPosteriorSegment.eqOn_common_interval
    {kappa c T s r : ℝ} {z0 : ℝ × ℝ}
    (hkappa : 0 < kappa) (hc : 0 < c) (hc1 : c < 1)
    (hT0 : 0 ≤ T) (hT1 : T < 1)
    (hs0 : 0 ≤ s) (hsT : s ≤ T) (hr0 : 0 ≤ r) (hrT : r ≤ T)
    (segS : ForwardPosteriorSegment kappa c z0 s)
    (segR : ForwardPosteriorSegment kappa c z0 r) :
    EqOn segS.curve segR.curve (Icc (0 : ℝ) (min s r)) := by
  obtain ⟨R, M, hR, hM, hpackage⟩ :=
    exists_uniform_segment_ball_and_velocity_bound
      (z0 := z0) hkappa hc hc1 hT0 hT1
  have hS := hpackage s segS hs0 hsT
  have hRseg := hpackage r segR hr0 hrT
  have hq0 : 0 ≤ min s r := le_min hs0 hr0
  have hqT : min s r ≤ T := (min_le_left s r).trans hsT
  apply VPSP.RadialTwistPosteriorCharacteristicUniqueness.eqOn_of_actual_posterior_solutions_mem_closedBall
    hc hc1.le hq0 (hqT.trans_lt hT1) hR
  · exact segS.continuousOn.mono (Icc_subset_Icc_right (min_le_left _ _))
  · intro t ht
    exact segS.hasDerivWithinAt t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  · intro t ht
    have hn := hS.1 t ⟨ht.1, ht.2.le.trans (min_le_left _ _)⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hn
  · exact segR.continuousOn.mono (Icc_subset_Icc_right (min_le_right _ _))
  · intro t ht
    exact segR.hasDerivWithinAt t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  · intro t ht
    have hn := hRseg.1 t ⟨ht.1, ht.2.le.trans (min_le_right _ _)⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hn
  · exact segS.initial.trans segR.initial.symm

/-- A compact field-norm bound gives a sharp time modulus for one actual
segment.  This is the endpoint-Cauchy estimate used by the direct CM5 limit
construction; importantly, its constant is the uniform `M` selected above. -/
theorem ForwardPosteriorSegment.dist_le_velocity_bound_mul_time
    {kappa c s M : ℝ} {z0 : ℝ × ℝ}
    (hc : 0 < c) (hs1 : s < 1)
    (seg : ForwardPosteriorSegment kappa c z0 s)
    (hnorm : ∀ t ∈ Icc (0 : ℝ) s,
      ‖posteriorVelocity kappa c t (seg.curve t)‖ ≤ M)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) s)
    (hy : y ∈ Icc (0 : ℝ) s) (hxy : x ≤ y) :
    dist (seg.curve x) (seg.curve y) ≤ M * (y - x) := by
  let v := fun t => posteriorVelocity kappa c t (seg.curve t)
  have hvcont : ContinuousOn v (Icc (0 : ℝ) s) := by
    intro t ht
    have hjoint := parameterizedPosteriorVelocity_continuousAt
      (κ := kappa) (p := (c, (t, seg.curve t))) hc (ht.2.trans_lt hs1)
    have hparameter : ContinuousWithinAt
        (fun r : ℝ => ((c, (r, seg.curve r)) : PosteriorParameter))
        (Icc (0 : ℝ) s) t := by
      exact continuousWithinAt_const.prodMk
        (continuousWithinAt_id.prodMk (seg.continuousOn t ht))
    simpa [v, Function.comp_def, parameterizedPosteriorVelocity] using
      (ContinuousAt.comp_continuousWithinAt
        (f := fun r : ℝ => ((c, (r, seg.curve r)) : PosteriorParameter))
        hjoint hparameter)
  have hs0 : 0 ≤ s := hx.1.trans hx.2
  have hvcontU : ContinuousOn v (uIcc (0 : ℝ) s) := by
    rwa [uIcc_of_le hs0]
  have hvInt : IntervalIntegrable v volume 0 s := hvcontU.intervalIntegrable
  have hvInt0x : IntervalIntegrable v volume 0 x :=
    hvInt.mono_set (by grind [uIcc])
  have hvIntxy : IntervalIntegrable v volume x y :=
    hvInt.mono_set (by grind [uIcc])
  have hxEq := seg.integralEquation hc hs1 hx
  have hyEq := seg.integralEquation hc hs1 hy
  have hdiff : seg.curve y - seg.curve x = ∫ t in x..y, v t := by
    rw [hyEq, hxEq]
    rw [← intervalIntegral.integral_add_adjacent_intervals hvInt0x hvIntxy]
    abel
  rw [dist_eq_norm, norm_sub_rev, hdiff]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := v) (C := M) (a := x) (b := y) (by
      intro t ht
      apply hnorm t
      have ht' : x < t ∧ t ≤ y := by
        simpa [hxy] using ht
      have htxy : t ∈ Icc x y := ⟨ht'.1.le, ht'.2⟩
      exact ⟨hx.1.trans htxy.1, htxy.2.trans hy.2⟩)
  simpa [abs_of_nonneg (sub_nonneg.mpr hxy)] using hbound

/-- Uniform endpoint modulus for any two compatible segments.  Consequently,
endpoints along an increasing terminal-time sequence are Cauchy whenever the
times are Cauchy. -/
theorem exists_uniform_endpoint_time_modulus
    {kappa c T : ℝ} {z0 : ℝ × ℝ}
    (hkappa : 0 < kappa) (hc : 0 < c) (hc1 : c < 1)
    (hT0 : 0 ≤ T) (hT1 : T < 1) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (s r : ℝ)
        (segS : ForwardPosteriorSegment kappa c z0 s)
        (segR : ForwardPosteriorSegment kappa c z0 r),
        0 ≤ s → s ≤ r → r ≤ T →
        dist (segS.curve s) (segR.curve r) ≤ M * (r - s) := by
  obtain ⟨R, M, hR, hM, hpackage⟩ :=
    exists_uniform_segment_ball_and_velocity_bound
      (z0 := z0) hkappa hc hc1 hT0 hT1
  refine ⟨M, hM, ?_⟩
  intro s r segS segR hs0 hsr hrT
  have hr0 : 0 ≤ r := hs0.trans hsr
  have hcompat := segS.eqOn_common_interval
    hkappa hc hc1 hT0 hT1 hs0 (hsr.trans hrT) hr0 hrT segR
  have hAtS : segS.curve s = segR.curve s := by
    apply hcompat
    simpa [min_eq_left hsr] using (⟨hs0, le_rfl⟩ : s ∈ Icc (0 : ℝ) s)
  rw [hAtS]
  have hRpackage := hpackage r segR hr0 hrT
  exact segR.dist_le_velocity_bound_mul_time hc (hrT.trans_lt hT1)
    hRpackage.2
    ⟨hs0, hsr⟩ ⟨hr0, le_rfl⟩ hsr

/-- The endpoints of any increasing family of genuine segments form a
Cauchy sequence as soon as their terminal times converge.  This is the
sequential compactness step of CM5, derived from the actual ODE rather than
postulated as an Arzelà--Ascoli conclusion. -/
theorem cauchySeq_segment_endpoints_of_monotone_times
    {kappa c T s : ℝ} {z0 : ℝ × ℝ}
    (hkappa : 0 < kappa) (hc : 0 < c) (hc1 : c < 1)
    (hT0 : 0 ≤ T) (hT1 : T < 1)
    (u : ℕ → ℝ) (huMono : Monotone u)
    (hu0 : ∀ n, 0 ≤ u n) (huT : ∀ n, u n ≤ T)
    (huLim : Tendsto u atTop (nhds s))
    (seg : ∀ n, ForwardPosteriorSegment kappa c z0 (u n)) :
    CauchySeq (fun n => (seg n).curve (u n)) := by
  obtain ⟨M, hM, hmod⟩ :=
    exists_uniform_endpoint_time_modulus
      (z0 := z0) hkappa hc hc1 hT0 hT1
  have huCauchy : CauchySeq u := huLim.cauchySeq
  rw [Metric.cauchySeq_iff] at huCauchy ⊢
  intro eps heps
  have hMp : 0 < M + 1 := by linarith
  let delta := eps / (M + 1)
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  obtain ⟨N, hN⟩ := huCauchy delta hdelta
  refine ⟨N, ?_⟩
  intro m hm n hn
  rcases le_total n m with hnm | hmn
  · have htime := hN m hm n hn
    have horder : u n ≤ u m := huMono hnm
    have hendpoint := hmod (u n) (u m) (seg n) (seg m)
      (hu0 n) horder (huT m)
    calc
      dist ((seg m).curve (u m)) ((seg n).curve (u n)) =
          dist ((seg n).curve (u n)) ((seg m).curve (u m)) := dist_comm _ _
      _ ≤ M * (u m - u n) := hendpoint
      _ = M * dist (u m) (u n) := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr horder)]
      _ ≤ M * delta := mul_le_mul_of_nonneg_left htime.le hM
      _ < (M + 1) * delta := by nlinarith
      _ = eps := by
        dsimp only [delta]
        field_simp [hMp.ne']

  · have htime := hN m hm n hn
    have horder : u m ≤ u n := huMono hmn
    have hendpoint := hmod (u m) (u n) (seg m) (seg n)
      (hu0 m) horder (huT n)
    calc
      dist ((seg m).curve (u m)) ((seg n).curve (u n)) ≤
          M * (u n - u m) := hendpoint
      _ = M * dist (u m) (u n) := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr horder), neg_sub]
      _ ≤ M * delta := mul_le_mul_of_nonneg_left htime.le hM
      _ < (M + 1) * delta := by nlinarith
      _ = eps := by
        dsimp only [delta]
        field_simp [hMp.ne']

/-- Completeness of the observation plane turns the CM5 endpoint Cauchy
estimate into an actual limiting endpoint. -/
theorem exists_limit_of_monotone_segment_endpoints
    {kappa c T s : ℝ} {z0 : ℝ × ℝ}
    (hkappa : 0 < kappa) (hc : 0 < c) (hc1 : c < 1)
    (hT0 : 0 ≤ T) (hT1 : T < 1)
    (u : ℕ → ℝ) (huMono : Monotone u)
    (hu0 : ∀ n, 0 ≤ u n) (huT : ∀ n, u n ≤ T)
    (huLim : Tendsto u atTop (nhds s))
    (seg : ∀ n, ForwardPosteriorSegment kappa c z0 (u n)) :
    ∃ zStar : ℝ × ℝ,
      Tendsto (fun n => (seg n).curve (u n)) atTop (nhds zStar) := by
  exact cauchySeq_tendsto_of_complete
    (cauchySeq_segment_endpoints_of_monotone_times
      hkappa hc hc1 hT0 hT1 u huMono hu0 huT huLim seg)

/-- A canonical index whose segment extends strictly past `t`. -/
noncomputable def firstCoverIndex
    {s : ℝ} (u : ℕ → ℝ) (huLim : Tendsto u atTop (nhds s))
    (t : ℝ) (ht : t < s) : ℕ :=
  Nat.find ((huLim.eventually (Ioi_mem_nhds ht)).exists)

theorem lt_terminal_firstCoverIndex
    {s : ℝ} (u : ℕ → ℝ) (huLim : Tendsto u atTop (nhds s))
    (t : ℝ) (ht : t < s) :
    t < u (firstCoverIndex u huLim t ht) := by
  exact Nat.find_spec ((huLim.eventually (Ioi_mem_nhds ht)).exists)

/-- Direct-limit curve of a compatible increasing family.  Below `s` it is
read from any segment that covers the requested time; at `s` and beyond it
uses the separately constructed endpoint limit. -/
noncomputable def increasingSegmentLimitCurve
    {kappa c s : ℝ} {z0 : ℝ × ℝ}
    (u : ℕ → ℝ) (huLim : Tendsto u atTop (nhds s))
    (seg : ∀ n, ForwardPosteriorSegment kappa c z0 (u n))
    (zStar : ℝ × ℝ) : ℝ → ℝ × ℝ :=
  fun t => if ht : t < s then
    (seg (firstCoverIndex u huLim t ht)).curve t
  else zStar

theorem increasingSegmentLimitCurve_eq_of_lt_terminal
    {kappa c T s : ℝ} {z0 zStar : ℝ × ℝ}
    (hkappa : 0 < kappa) (hc : 0 < c) (hc1 : c < 1)
    (hT0 : 0 ≤ T) (hT1 : T < 1)
    (u : ℕ → ℝ) (hu0 : ∀ n, 0 ≤ u n) (huT : ∀ n, u n ≤ T)
    (huLim : Tendsto u atTop (nhds s))
    (seg : ∀ n, ForwardPosteriorSegment kappa c z0 (u n))
    {t : ℝ} (ht0 : 0 ≤ t) (hts : t < s) {n : ℕ} (htn : t < u n) :
    increasingSegmentLimitCurve u huLim seg zStar t = (seg n).curve t := by
  let j := firstCoverIndex u huLim t hts
  have htj : t < u j := lt_terminal_firstCoverIndex u huLim t hts
  have hcompat := (seg j).eqOn_common_interval
    hkappa hc hc1 hT0 hT1 (hu0 j) (huT j) (hu0 n) (huT n) (seg n)
  have heq := hcompat ⟨ht0, le_min htj.le htn.le⟩
  simpa [increasingSegmentLimitCurve, hts, j] using heq

/-- On every strict subterminal point, the direct-limit curve inherits the
actual posterior ODE derivative from one covering segment. -/
theorem increasingSegmentLimitCurve_hasDerivWithinAt
    {kappa c T s : ℝ} {z0 zStar : ℝ × ℝ}
    (hkappa : 0 < kappa) (hc : 0 < c) (hc1 : c < 1)
    (hT0 : 0 ≤ T) (hT1 : T < 1)
    (u : ℕ → ℝ) (hu0 : ∀ n, 0 ≤ u n)
    (huS : ∀ n, u n ≤ s) (huT : ∀ n, u n ≤ T)
    (huLim : Tendsto u atTop (nhds s))
    (seg : ∀ n, ForwardPosteriorSegment kappa c z0 (u n))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) s) :
    HasDerivWithinAt (increasingSegmentLimitCurve u huLim seg zStar)
      (posteriorVelocity kappa c t
        (increasingSegmentLimitCurve u huLim seg zStar t)) (Ici t) t := by
  let n := firstCoverIndex u huLim t ht.2
  have htn : t < u n := lt_terminal_firstCoverIndex u huLim t ht.2
  have hbase := (seg n).hasDerivWithinAt t ⟨ht.1, htn⟩
  have hIio : Iio (u n) ∈ nhdsWithin t (Ici t) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htn)
  have heq : increasingSegmentLimitCurve u huLim seg zStar
      =ᶠ[nhdsWithin t (Ici t)] (seg n).curve := by
    filter_upwards [self_mem_nhdsWithin, hIio] with x hxt hxn
    exact increasingSegmentLimitCurve_eq_of_lt_terminal
      (zStar := zStar) hkappa hc hc1 hT0 hT1 u hu0 huT huLim seg
      (ht.1.trans hxt) (hxn.trans_le (huS n)) hxn
  have heqt := increasingSegmentLimitCurve_eq_of_lt_terminal
    (zStar := zStar) hkappa hc hc1 hT0 hT1 u hu0 huT huLim seg ht.1 ht.2 htn
  simpa only [heqt] using hbase.congr_of_eventuallyEq heq heqt

/-- The direct-limit curve is continuous at the limiting terminal time.  The
proof combines endpoint convergence with the uniform velocity modulus; no
compactness or endpoint continuity is assumed. -/
theorem increasingSegmentLimitCurve_continuousWithinAt_terminal
    {kappa c T s : ℝ} {z0 zStar : ℝ × ℝ}
    (hkappa : 0 < kappa) (hc : 0 < c) (hc1 : c < 1)
    (hT0 : 0 ≤ T) (hT1 : T < 1)
    (u : ℕ → ℝ) (huMono : Monotone u)
    (hu0 : ∀ n, 0 ≤ u n) (huS : ∀ n, u n < s) (huT : ∀ n, u n ≤ T)
    (huLim : Tendsto u atTop (nhds s))
    (seg : ∀ n, ForwardPosteriorSegment kappa c z0 (u n))
    (hzLim : Tendsto (fun n => (seg n).curve (u n)) atTop (nhds zStar)) :
    ContinuousWithinAt (increasingSegmentLimitCurve u huLim seg zStar)
      (Icc (0 : ℝ) s) s := by
  obtain ⟨R, M, hR, hM, hpackage⟩ :=
    exists_uniform_segment_ball_and_velocity_bound
      (z0 := z0) hkappa hc hc1 hT0 hT1
  rw [Metric.continuousWithinAt_iff]
  intro eps heps
  have heps2 : 0 < eps / 2 := half_pos heps
  have hevent : ∀ᶠ n in atTop,
      dist ((seg n).curve (u n)) zStar < eps / 2 := by
    exact hzLim.eventually (Metric.ball_mem_nhds zStar heps2)
  obtain ⟨N, hN⟩ := (eventually_atTop.1 hevent)
  have hMp : 0 < M + 1 := by linarith
  let d₁ := eps / (2 * (M + 1))
  let d₂ := (s - u N) / 2
  let delta := min d₁ d₂
  have hd₁ : 0 < d₁ := by dsimp [d₁]; positivity
  have hd₂ : 0 < d₂ := by dsimp [d₂]; linarith [huS N]
  have hdelta : 0 < delta := lt_min hd₁ hd₂
  refine ⟨delta, hdelta, ?_⟩
  intro x hx hdist
  have hfs : increasingSegmentLimitCurve u huLim seg zStar s = zStar := by
    simp [increasingSegmentLimitCurve]
  by_cases hxs : x = s
  · subst x
    simp [heps]
  have hxslt : x < s := lt_of_le_of_ne hx.2 hxs
  have hdistEq : dist x s = s - x := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
  have hclose : s - x < delta := by simpa [hdistEq] using hdist
  have hUNx : u N < x := by
    have hd2bound : delta ≤ d₂ := min_le_right _ _
    dsimp [d₂] at hd2bound
    linarith
  let j := firstCoverIndex u huLim x hxslt
  have hxj : x < u j := lt_terminal_firstCoverIndex u huLim x hxslt
  have hNj : N ≤ j := by
    by_contra hnot
    have hjN : j < N := Nat.lt_of_not_ge hnot
    have hujN : u j ≤ u N := huMono hjN.le
    linarith
  have hzclose : dist ((seg j).curve (u j)) zStar < eps / 2 := hN j hNj
  have hfunx : increasingSegmentLimitCurve u huLim seg zStar x = (seg j).curve x :=
    increasingSegmentLimitCurve_eq_of_lt_terminal
      (zStar := zStar) hkappa hc hc1 hT0 hT1 u hu0 huT huLim seg hx.1 hxslt hxj
  have hjpackage := hpackage (u j) (seg j) (hu0 j) (huT j)
  have hwithin := (seg j).dist_le_velocity_bound_mul_time
    hc ((huT j).trans_lt hT1) hjpackage.2
    ⟨hx.1, hxj.le⟩ ⟨hu0 j, le_rfl⟩ hxj.le
  have htime : M * (u j - x) ≤ M * (s - x) := by
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (huS j).le x) hM
  have hd1bound : delta ≤ d₁ := min_le_left _ _
  have hsmall : M * (s - x) < eps / 2 := by
    calc
      M * (s - x) ≤ M * delta :=
        mul_le_mul_of_nonneg_left hclose.le hM
      _ < (M + 1) * delta := by nlinarith
      _ ≤ (M + 1) * d₁ :=
        mul_le_mul_of_nonneg_left hd1bound hMp.le
      _ = eps / 2 := by
        dsimp only [d₁]
        field_simp [hMp.ne']
  rw [hfs, hfunx]
  exact (dist_triangle _ ((seg j).curve (u j)) _).trans_lt
    ((add_lt_add ((hwithin.trans htime).trans_lt hsmall) hzclose).trans_eq (by
      rw [add_halves]))

theorem increasingSegmentLimitCurve_continuousOn
    {kappa c T s : ℝ} {z0 zStar : ℝ × ℝ}
    (hkappa : 0 < kappa) (hc : 0 < c) (hc1 : c < 1)
    (hT0 : 0 ≤ T) (hT1 : T < 1)
    (u : ℕ → ℝ) (huMono : Monotone u)
    (hu0 : ∀ n, 0 ≤ u n) (huS : ∀ n, u n < s) (huT : ∀ n, u n ≤ T)
    (huLim : Tendsto u atTop (nhds s))
    (seg : ∀ n, ForwardPosteriorSegment kappa c z0 (u n))
    (hzLim : Tendsto (fun n => (seg n).curve (u n)) atTop (nhds zStar)) :
    ContinuousOn (increasingSegmentLimitCurve u huLim seg zStar)
      (Icc (0 : ℝ) s) := by
  intro t ht
  by_cases hts : t = s
  · subst t
    exact increasingSegmentLimitCurve_continuousWithinAt_terminal
      hkappa hc hc1 hT0 hT1 u huMono hu0 huS huT huLim seg hzLim
  have htslt : t < s := lt_of_le_of_ne ht.2 hts
  let n := firstCoverIndex u huLim t htslt
  have htn : t < u n := lt_terminal_firstCoverIndex u huLim t htslt
  have hbase := (seg n).continuousOn t ⟨ht.1, htn.le⟩
  have hIio : Iio (u n) ∈ nhdsWithin t (Icc (0 : ℝ) s) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htn)
  have hdomain : Icc (0 : ℝ) (u n) ∈ nhdsWithin t (Icc (0 : ℝ) s) := by
    exact mem_of_superset (inter_mem self_mem_nhdsWithin hIio) (by
      intro x hx
      exact ⟨hx.1.1, hx.2.le⟩)
  have hbase' : ContinuousWithinAt (seg n).curve (Icc (0 : ℝ) s) t :=
    hbase.mono_of_mem_nhdsWithin hdomain
  have heq : increasingSegmentLimitCurve u huLim seg zStar
      =ᶠ[nhdsWithin t (Icc (0 : ℝ) s)] (seg n).curve := by
    filter_upwards [self_mem_nhdsWithin, hIio] with x hx hxn
    exact increasingSegmentLimitCurve_eq_of_lt_terminal
      (zStar := zStar) hkappa hc hc1 hT0 hT1 u hu0 huT huLim seg
      hx.1 (hxn.trans (huS n)) hxn
  have heqt := increasingSegmentLimitCurve_eq_of_lt_terminal
    (zStar := zStar) hkappa hc hc1 hT0 hT1 u hu0 huT huLim seg ht.1 htslt htn
  exact hbase'.congr_of_eventuallyEq heq heqt

/-- Increasing compatible actual segments close to a genuine segment at the
limit time.  This is the analytic sequential-closedness gate used by CM5. -/
theorem exists_forwardPosteriorSegment_of_monotone_limit
    {kappa c T s : ℝ} {z0 : ℝ × ℝ}
    (hkappa : 0 < kappa) (hc : 0 < c) (hc1 : c < 1)
    (hT0 : 0 ≤ T) (hT1 : T < 1)
    (u : ℕ → ℝ) (huMono : Monotone u)
    (hu0 : ∀ n, 0 ≤ u n) (huS : ∀ n, u n < s) (huT : ∀ n, u n ≤ T)
    (huLim : Tendsto u atTop (nhds s))
    (seg : ∀ n, ForwardPosteriorSegment kappa c z0 (u n)) :
    Nonempty (ForwardPosteriorSegment kappa c z0 s) := by
  obtain ⟨zStar, hzLim⟩ := exists_limit_of_monotone_segment_endpoints
    hkappa hc hc1 hT0 hT1 u huMono hu0 huT huLim seg
  let curve := increasingSegmentLimitCurve u huLim seg zStar
  have hs0 : 0 ≤ s := (hu0 0).trans (huS 0).le
  have hspos : 0 < s := (hu0 0).trans_lt (huS 0)
  have hzeroCover : 0 < u (firstCoverIndex u huLim 0 hspos) :=
    lt_terminal_firstCoverIndex u huLim 0 hspos
  have hinitial : curve 0 = z0 := by
    dsimp [curve]
    rw [increasingSegmentLimitCurve_eq_of_lt_terminal
      (zStar := zStar) hkappa hc hc1 hT0 hT1 u hu0 huT huLim seg
      le_rfl hspos hzeroCover]
    exact (seg (firstCoverIndex u huLim 0 hspos)).initial
  refine ⟨{
    curve := curve
    initial := hinitial
    continuousOn := ?_
    hasDerivWithinAt := ?_ }⟩
  · exact increasingSegmentLimitCurve_continuousOn
      hkappa hc hc1 hT0 hT1 u huMono hu0 huS huT huLim seg hzLim
  · intro t ht
    exact increasingSegmentLimitCurve_hasDerivWithinAt
      hkappa hc hc1 hT0 hT1 u hu0 (fun n => (huS n).le) huT huLim seg ht

def runningMax (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => v 0
  | n + 1 => max (runningMax v n) (v (n + 1))

theorem runningMax_monotone (v : ℕ → ℝ) : Monotone (runningMax v) := by
  apply monotone_nat_of_le_succ
  intro n
  simp [runningMax]

theorem le_runningMax (v : ℕ → ℝ) : ∀ n, v n ≤ runningMax v n := by
  intro n
  induction n with
  | zero => rfl
  | succ n => simp [runningMax]

theorem runningMax_lt_of_forall_lt {v : ℕ → ℝ} {a : ℝ}
    (h : ∀ n, v n < a) : ∀ n, runningMax v n < a := by
  intro n
  induction n with
  | zero => simpa [runningMax] using h 0
  | succ n ih => simpa [runningMax, max_lt_iff] using ⟨ih, h (n + 1)⟩

theorem runningMax_mem_of_forall_mem {v : ℕ → ℝ} {E : Set ℝ}
    (h : ∀ n, v n ∈ E) : ∀ n, runningMax v n ∈ E := by
  intro n
  induction n with
  | zero => simpa [runningMax] using h 0
  | succ n ih =>
      rcases le_total (runningMax v n) (v (n + 1)) with hle | hle
      · simpa [runningMax, max_eq_right hle] using h (n + 1)
      · simpa [runningMax, max_eq_left hle] using ih

theorem runningMax_tendsto_of_tendsto_of_forall_lt
    {v : ℕ → ℝ} {a : ℝ}
    (hv : Tendsto v atTop (nhds a)) (hlt : ∀ n, v n < a) :
    Tendsto (runningMax v) atTop (nhds a) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    hv tendsto_const_nhds (le_runningMax v) (fun n => (runningMax_lt_of_forall_lt hlt n).le)

/-- **CM5 sequential closedness.**  Limits of genuine extendable times are
genuine extendable times.  An arbitrary convergent sequence is monotonized
by finite running maxima; compatibility and the endpoint modulus then build
the actual limiting segment. -/
theorem posteriorExtendableTimes_isClosed
    {kappa c T : ℝ} {z0 : ℝ × ℝ}
    (hkappa : 0 < kappa) (hc : 0 < c) (hc1 : c < 1)
    (hT0 : 0 ≤ T) (hT1 : T < 1) :
    IsClosed (posteriorExtendableTimes kappa c T z0) := by
  rw [← isSeqClosed_iff_isClosed]
  intro v y hvMem hvLim
  have hyIcc : y ∈ Icc (0 : ℝ) T := by
    exact isClosed_Icc.mem_of_tendsto hvLim
      (Eventually.of_forall fun n => (hvMem n).1)
  by_cases hcross : ∃ n, y ≤ v n
  · obtain ⟨n, hyn⟩ := hcross
    exact posteriorExtendableTimes_lower (hvMem n) hyIcc.1 hyn
  · have hvlt : ∀ n, v n < y := by
      intro n
      exact lt_of_not_ge (fun h => hcross ⟨n, h⟩)
    let u := runningMax v
    have huMem : ∀ n, u n ∈ posteriorExtendableTimes kappa c T z0 := by
      simpa [u] using runningMax_mem_of_forall_mem hvMem
    have huMono : Monotone u := by simpa [u] using runningMax_monotone v
    have huLim : Tendsto u atTop (nhds y) := by
      simpa [u] using runningMax_tendsto_of_tendsto_of_forall_lt hvLim hvlt
    have huLt : ∀ n, u n < y := by
      simpa [u] using runningMax_lt_of_forall_lt hvlt
    let seg : ∀ n, ForwardPosteriorSegment kappa c z0 (u n) :=
      fun n => Classical.choice (huMem n).2
    have hlimit := exists_forwardPosteriorSegment_of_monotone_limit
      hkappa hc hc1 hT0 hT1 u huMono
      (fun n => (huMem n).1.1) huLt (fun n => (huMem n).1.2) huLim seg
    exact ⟨hyIcc, hlimit⟩

/-- Abstract finite-endpoint continuation contradiction.  For a nonempty,
bounded, closed extendable-time set, strict local extension of every member
below `T` forces the maximal time to equal `T`. -/
theorem sSup_extendableTimes_eq_terminal
    {E : Set ℝ} {T : ℝ}
    (hzero : (0 : ℝ) ∈ E) (hupper : ∀ s ∈ E, s ≤ T)
    (hclosed : IsClosed E)
    (hextend : ∀ s ∈ E, s < T → ∃ r ∈ E, s < r) :
    sSup E = T := by
  have hnonempty : E.Nonempty := ⟨0, hzero⟩
  have hbdd : BddAbove E := ⟨T, hupper⟩
  have hsupLe : sSup E ≤ T := csSup_le hnonempty hupper
  by_contra hne
  have hsupLt : sSup E < T := lt_of_le_of_ne hsupLe hne
  have hsupMem : sSup E ∈ E := by
    exact hclosed.csSup_mem hnonempty hbdd
  obtain ⟨r, hrE, hsupR⟩ := hextend (sSup E) hsupMem hsupLt
  exact (not_lt_of_ge (le_csSup hbdd hrE)) hsupR

/-- Specialized maximal-time interface for the actual posterior extendable
set.  The two remaining inputs are stated at their exact mathematical level:
closedness under terminal limits and strict restart extension. -/
theorem sSup_posteriorExtendableTimes_eq_terminal
    {kappa c T : ℝ} {z0 : ℝ × ℝ} (hT0 : 0 ≤ T)
    (hclosed : IsClosed (posteriorExtendableTimes kappa c T z0))
    (hextend : ∀ s ∈ posteriorExtendableTimes kappa c T z0, s < T →
      ∃ r ∈ posteriorExtendableTimes kappa c T z0, s < r) :
    sSup (posteriorExtendableTimes kappa c T z0) = T := by
  apply sSup_extendableTimes_eq_terminal
    (zero_mem_posteriorExtendableTimes hT0 z0)
  · intro s hs
    exact hs.1.2
  · exact hclosed
  · exact hextend

/-- Fully instantiated CM5 maximal-continuation theorem: both closedness and
strict extension are derived from the posterior ODE and CM4. -/
theorem sSup_actual_posteriorExtendableTimes_eq_terminal
    {kappa c T : ℝ} {z0 : ℝ × ℝ}
    (hkappa : 0 < kappa) (hc : 0 < c) (hc1 : c < 1)
    (hT0 : 0 ≤ T) (hT1 : T < 1) :
    sSup (posteriorExtendableTimes kappa c T z0) = T := by
  exact sSup_posteriorExtendableTimes_eq_terminal hT0
    (posteriorExtendableTimes_isClosed hkappa hc hc1 hT0 hT1)
    (posteriorExtendableTimes_strict_extension hkappa hc hc1 hT0 hT1)

/-- A genuine actual posterior characteristic exists on every fixed compact
preterminal interval.  This is obtained from the now-closed maximal-time set,
not assumed as global input. -/
theorem exists_actual_posterior_characteristic_on_compact_preterminal
    {kappa c T : ℝ} {z0 : ℝ × ℝ}
    (hkappa : 0 < kappa) (hc : 0 < c) (hc1 : c < 1)
    (hT0 : 0 ≤ T) (hT1 : T < 1) :
    Nonempty (ForwardPosteriorSegment kappa c z0 T) := by
  let E := posteriorExtendableTimes kappa c T z0
  have hclosed : IsClosed E :=
    posteriorExtendableTimes_isClosed hkappa hc hc1 hT0 hT1
  have hnonempty : E.Nonempty :=
    ⟨0, zero_mem_posteriorExtendableTimes hT0 z0⟩
  have hbdd : BddAbove E := posteriorExtendableTimes_bddAbove kappa c T z0
  have hsupMem : sSup E ∈ E := hclosed.csSup_mem hnonempty hbdd
  have hsupEq : sSup E = T :=
    sSup_actual_posteriorExtendableTimes_eq_terminal hkappa hc hc1 hT0 hT1
  rw [hsupEq] at hsupMem
  exact hsupMem.2

end

end VPSP.RadialTwistPosteriorMaximalContinuation

#print axioms VPSP.RadialTwistPosteriorMaximalContinuation.sSup_extendableTimes_eq_terminal
#print axioms VPSP.RadialTwistPosteriorMaximalContinuation.sSup_posteriorExtendableTimes_eq_terminal
#print axioms VPSP.RadialTwistPosteriorMaximalContinuation.posteriorExtendableTimes_strict_extension
#print axioms VPSP.RadialTwistPosteriorMaximalContinuation.exists_uniform_segment_ball_and_velocity_bound
#print axioms VPSP.RadialTwistPosteriorMaximalContinuation.ForwardPosteriorSegment.eqOn_common_interval
#print axioms VPSP.RadialTwistPosteriorMaximalContinuation.ForwardPosteriorSegment.dist_le_velocity_bound_mul_time
#print axioms VPSP.RadialTwistPosteriorMaximalContinuation.exists_uniform_endpoint_time_modulus
#print axioms VPSP.RadialTwistPosteriorMaximalContinuation.cauchySeq_segment_endpoints_of_monotone_times
#print axioms VPSP.RadialTwistPosteriorMaximalContinuation.exists_limit_of_monotone_segment_endpoints
#print axioms VPSP.RadialTwistPosteriorMaximalContinuation.increasingSegmentLimitCurve_hasDerivWithinAt
#print axioms VPSP.RadialTwistPosteriorMaximalContinuation.increasingSegmentLimitCurve_continuousWithinAt_terminal
#print axioms VPSP.RadialTwistPosteriorMaximalContinuation.exists_forwardPosteriorSegment_of_monotone_limit
#print axioms VPSP.RadialTwistPosteriorMaximalContinuation.posteriorExtendableTimes_isClosed
#print axioms VPSP.RadialTwistPosteriorMaximalContinuation.sSup_actual_posteriorExtendableTimes_eq_terminal
#print axioms VPSP.RadialTwistPosteriorMaximalContinuation.exists_actual_posterior_characteristic_on_compact_preterminal
