import Research.NoiseSelectedRectification.P2ActualFullRectangleDCT
import Research.NoiseSelectedRectification.P2NormalOnlyAffineRescaling

namespace VPSP.P2ActualRectangleLimitPositive

open Set Filter Topology MeasureTheory Metric
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSInverseDensityFloor VPSP.P2NSRSInverseResidualUpper
open VPSP.P2NSRSLocalEvidenceLower VPSP.P2RectangleGaussianLower
open VPSP.P2ActualFullRectangleDCT VPSP.P2FullRectangleRescaledDCT

noncomputable section

theorem exists_rawRectangle_integral_lower
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    {r : ℝ} (hr : 0 < r)
    (hc1 : ∀ p ∈ closedBall
        (euclideanRankSelectedProductCoordinate data.forward (hclean.1.of_le (by norm_num)) x x).fst r ×ˢ
        closedBall (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).snd r,
      ContDiffAt ℝ 1 (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) (WithLp.toLp 2 p)) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    ∃ c : ℝ, 0 < c ∧ ∃ delta : ℝ, 0 < delta ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ delta →
        c * epsilon ^ data.normalRank x ≤
          ∫ p in closedBall p0.fst r ×ˢ closedBall p0.snd r,
            actualRawMultiplier hclean prior x p *
              residualGaussianLikelihood data epsilon (Xi (WithLp.toLp 2 p)) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  let phi : NSRSAmbient d → NSRSAmbient d := fun w => Xi (e w)
  let C := closedBall p0.fst r ×ˢ closedBall p0.snd r
  have hC : IsCompact C := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hH : ContinuousOn (actualRawMultiplier hclean prior x) C := by
    intro p hp
    have hphi : ContDiffAt ℝ 1 phi (e.symm (WithLp.toLp 2 p)) := by
      have hh : ContDiffAt ℝ 1 Xi (e (e.symm (WithLp.toLp 2 p))) := by simpa using hc1 p hp
      exact hh.comp _ e.contDiff.contDiffAt
    have hcoord : Continuous (fun q : RawCoordinate data x => e.symm (WithLp.toLp 2 q)) :=
      e.symm.continuous.comp (WithLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).continuous
    have hout : ContinuousAt (fun w : NSRSAmbient d => |(fderiv ℝ phi w).det|)
        (e.symm (WithLp.toLp 2 p)) :=
      (ContinuousLinearMap.continuous_det.continuousAt.comp
        (hphi.continuousAt_fderiv (by norm_num))).abs
    have hdet := hout.comp (f := fun q : RawCoordinate data x => e.symm (WithLp.toLp 2 q))
      (x := p) (hcoord.continuousAt (x := p))
    have hraw := (hc1 p hp).comp p WithLp.contDiff_toLp.contDiffAt
    exact (hdet.mul (prior.continuous_gaussianDensity.continuousAt.comp
      (f := fun q : RawCoordinate data x => Xi (WithLp.toLp 2 q)) (x := p)
      hraw.continuousAt)).continuousWithinAt
  have hXi : ContinuousOn (fun p => Xi (WithLp.toLp 2 p)) C := by
    intro p hp
    exact ((hc1 p hp).comp p WithLp.contDiff_toLp.contDiffAt).continuousAt.continuousWithinAt
  obtain ⟨rA, hrA, cA, hcA, hA⟩ := exists_pos_radius_liveDensity_lower hclean howner prior alpha hx
  obtain ⟨rL, hrL, L, hL⟩ := exists_pos_radius_gaussianLikelihood_lower data hclean howner alpha hx
  let s := min r (min (rA / 2) (rL / 2))
  have hs : 0 < s := lt_min hr (lt_min (half_pos hrA) (half_pos hrL))
  let D := closedBall p0.fst s ×ˢ closedBall p0.snd s
  have hD : IsCompact D := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hDC : D ⊆ C := prod_mono (closedBall_subset_closedBall (min_le_left _ _))
    (closedBall_subset_closedBall (min_le_left _ _))
  have hDA : ∀ p ∈ D, WithLp.toLp 2 p ∈ closedBall p0 rA := by
    intro p hp
    have hsA : s ≤ rA / 2 := (min_le_right _ _).trans (min_le_left _ _)
    exact mem_closedBall_of_coordinate_bounds p0 (WithLp.toLp 2 p) hrA.le
      (hp.1.trans hsA) (hp.2.trans hsA)
  have hDL : ∀ p ∈ D, WithLp.toLp 2 p ∈ closedBall p0 rL := by
    intro p hp
    have hsL : s ≤ rL / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact mem_closedBall_of_coordinate_bounds p0 (WithLp.toLp 2 p) hrL.le
      (hp.1.trans hsL) (hp.2.trans hsL)
  have hfst : p0.fst = derivativeRangeProjection (fderiv ℝ data.forward x) data.target := by
    change derivativeRangeProjection (fderiv ℝ data.forward x) (data.forward x) = _
    rw [forward_eq_target_of_mem_stratum data alpha hx]
  let cN := Real.exp (-((L : ℝ) ^ 2 / 2)) *
    volume.real (ball (0 : (fderiv ℝ data.forward x).toLinearMap.range) 1)
  let cT := volume.real (closedBall p0.snd s)
  have hcN : 0 < cN := mul_pos (Real.exp_pos _) (ENNReal.toReal_pos
    (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne)
  have hcT : 0 < cT := ENNReal.toReal_pos
    (measure_closedBall_pos volume p0.snd hs).ne' measure_closedBall_lt_top.ne
  refine ⟨cA * (cN * cT), mul_pos hcA (mul_pos hcN hcT), s, hs, ?_⟩
  intro epsilon hepsilon hsmall
  let G := fun p : RawCoordinate data x =>
    Real.exp (-((L : ℝ) * ‖p.1 - p0.fst‖) ^ 2 / (2 * epsilon ^ 2))
  let F := fun p : RawCoordinate data x => actualRawMultiplier hclean prior x p *
    residualGaussianLikelihood data epsilon (Xi (WithLp.toLp 2 p))
  have hFc : ContinuousOn F C := hH.mul
    ((continuous_residualGaussianLikelihood data hclean epsilon).continuousOn.comp hXi (mapsTo_univ _ _))
  have hFint : IntegrableOn F C volume := hFc.integrableOn_compact hC
  have hFnonneg : ∀ p, 0 ≤ F p := fun p => mul_nonneg
    (mul_nonneg (abs_nonneg _) (prior.density_nonneg _)) (Real.exp_nonneg _)
  have hmono : (∫ p in D, F p) ≤ ∫ p in C, F p :=
    setIntegral_mono_set hFint (Eventually.of_forall hFnonneg) (Eventually.of_forall hDC)
  have hGD : Continuous G := by change Continuous (fun p : RawCoordinate data x => _); fun_prop
  have hcomp : cA * (∫ p in D, G p) ≤ ∫ p in D, F p := by
    rw [← integral_const_mul]
    apply integral_mono_ae ((hGD.continuousOn.integrableOn_compact hD).const_mul cA)
      (hFint.mono_set hDC)
    filter_upwards [ae_restrict_mem hD.measurableSet] with p hp
    have ha : cA ≤ actualRawMultiplier hclean prior x p := hA _ (hDA p hp)
    have hg : G p ≤ residualGaussianLikelihood data epsilon (Xi (WithLp.toLp 2 p)) := by
      simpa only [G, WithLp.toLp_fst, hfst] using hL _ (hDL p hp) epsilon hepsilon
    exact mul_le_mul ha hg (Real.exp_nonneg _) (hcA.le.trans ha)
  have hN := normalGaussian_integral_ge_noise_pow p0.fst hs L.coe_nonneg hepsilon hsmall
  have hGbound : (cN * cT) * epsilon ^ data.normalRank x ≤ ∫ p in D, G p := by
    have hprod := setIntegral_prod_mul
      (fun a => Real.exp (-((L : ℝ) * ‖a - p0.fst‖) ^ 2 / (2 * epsilon ^ 2)))
      (fun _ : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker => (1 : ℝ))
      (closedBall p0.fst s) (closedBall p0.snd s)
      (μ := volume) (ν := volume)
    have heq : (∫ p in D, G p) =
        (∫ a in closedBall p0.fst s,
          Real.exp (-((L : ℝ) * ‖a - p0.fst‖) ^ 2 / (2 * epsilon ^ 2))) * cT := by
      simpa only [D, G, mul_one, integral_const, smul_eq_mul, Measure.real,
        Measure.restrict_apply_univ, Measure.volume_eq_prod, cT] using hprod
    rw [heq]
    change cN * epsilon ^ data.normalRank x ≤ _ at hN
    calc
      (cN * cT) * epsilon ^ data.normalRank x =
          (cN * epsilon ^ data.normalRank x) * cT := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hN hcT.le
  calc
    (cA * (cN * cT)) * epsilon ^ data.normalRank x =
        cA * ((cN * cT) * epsilon ^ data.normalRank x) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hGbound hcA.le).trans (hcomp.trans hmono)


/-- Any actual raw rectangle with C1 geometry and the proved scalar DCT has a
strictly positive, genuinely integrable limiting coefficient. -/
theorem actualRectangleLimit_pos_of_tendsto
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    {r : ℝ} (hr : 0 < r) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    (∀ p ∈ closedBall p0.fst r ×ˢ closedBall p0.snd r,
      ContDiffAt ℝ 1 Xi (WithLp.toLp 2 p)) →
    Tendsto (fun epsilon : ℝ => ∫ p : RawCoordinate data x,
      rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
        (actualRawResidual data hclean x) (actualRawMultiplier hclean prior x) epsilon p)
      (𝓝[>] (0 : ℝ)) (𝓝 (actualRectangleLimit hclean prior x r)) →
    0 < actualRectangleLimit hclean prior x r ∧
    Integrable (fun p : RawCoordinate data x =>
      (closedBall p0.snd r).indicator (fun t => actualRawMultiplier hclean prior x (p0.fst, t) *
        Real.exp (-‖fderiv ℝ (actualRawResidual data hclean x) (p0.fst, t) (p.1, 0)‖ ^ 2 / 2)) p.2)
      volume := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  dsimp only
  intro hc1 hlimit
  obtain ⟨c, hc, delta, hdelta, hlower⟩ :=
    exists_rawRectangle_integral_lower hclean howner prior alpha hx hr
      hc1
  have hevent : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), c ≤
      ∫ p : RawCoordinate data x,
        rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
          (actualRawResidual data hclean x) (actualRawMultiplier hclean prior x) epsilon p := by
    filter_upwards [Ioc_mem_nhdsGT hdelta] with epsilon hepsilon
    have heps : 0 < epsilon := hepsilon.1
    have hdiv := (le_div_iff₀ (pow_pos heps (data.normalRank x))).mpr
      (hlower epsilon heps hepsilon.2)
    have hscale := VPSP.P2NormalOnlyAffineRescaling.setIntegral_div_noise_pow_eq_indicator
      (volume : Measure (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
      p0.fst heps (closedBall p0.fst r ×ˢ closedBall p0.snd r)
      (isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet)
      (fun p : RawCoordinate data x => actualRawMultiplier hclean prior x p *
        residualGaussianLikelihood data epsilon (Xi (WithLp.toLp 2 p)))
    have heq : (∫ p in closedBall p0.fst r ×ˢ closedBall p0.snd r,
        actualRawMultiplier hclean prior x p *
          residualGaussianLikelihood data epsilon (Xi (WithLp.toLp 2 p))) /
          epsilon ^ data.normalRank x =
        ∫ p : RawCoordinate data x,
          rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
            (actualRawResidual data hclean x) (actualRawMultiplier hclean prior x) epsilon p := by
      simp only [Measure.volume_eq_prod] at hscale ⊢
      exact hscale
    exact heq ▸ hdiv
  have hpos : 0 < actualRectangleLimit hclean prior x r :=
    hc.trans_le (tendsto_le_of_eventuallyLE tendsto_const_nhds hlimit hevent)
  refine ⟨hpos, ?_⟩
  by_contra hnot
  have hzero : actualRectangleLimit hclean prior x r = 0 := integral_undef hnot
  exact hpos.ne' hzero


/-- Strict positivity is obtained from actual finite-noise density and residual
bounds on a smaller rectangle, retaining the original DCT radius. -/
theorem exists_actualRectangle_positive_integrable_limit
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let chart := euclideanRankSelectedProductChart data.forward hf x
    ∃ r : ℝ, 0 < r ∧
      (∀ p ∈ closedBall p0.fst r ×ˢ closedBall p0.snd r,
        WithLp.toLp 2 p ∈ chart.target ∧
        Xi (WithLp.toLp 2 p) = chart.symm (WithLp.toLp 2 p) ∧
        ContDiffAt ℝ 1 Xi (WithLp.toLp 2 p)) ∧
      Tendsto (fun epsilon : ℝ => ∫ p : RawCoordinate data x,
        rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
          (actualRawResidual data hclean x) (actualRawMultiplier hclean prior x) epsilon p)
        (𝓝[>] (0 : ℝ)) (𝓝 (actualRectangleLimit hclean prior x r)) ∧
      0 < actualRectangleLimit hclean prior x r ∧
      Integrable (fun p : RawCoordinate data x =>
        (closedBall p0.snd r).indicator (fun t => actualRawMultiplier hclean prior x (p0.fst, t) *
          Real.exp (-‖fderiv ℝ (actualRawResidual data hclean x) (p0.fst, t) (p.1, 0)‖ ^ 2 / 2)) p.2)
        volume := by
  obtain ⟨r, hr, hgeom, hlimit⟩ :=
    exists_actualRectangle_fullNormal_tangent_limit hclean howner prior alpha hx
  obtain ⟨hpos, hint⟩ := actualRectangleLimit_pos_of_tendsto hclean howner prior alpha hx hr
    (fun p hp => (hgeom p hp).2.2) hlimit
  exact ⟨r, hr, hgeom, hlimit, hpos, hint⟩

end
end VPSP.P2ActualRectangleLimitPositive

#print axioms VPSP.P2ActualRectangleLimitPositive.exists_rawRectangle_integral_lower
#print axioms VPSP.P2ActualRectangleLimitPositive.exists_actualRectangle_positive_integrable_limit

#print axioms VPSP.P2ActualRectangleLimitPositive.actualRectangleLimit_pos_of_tendsto
