import Research.NoiseSelectedRectification.P2ActualBochnerSliceArea
import Research.NoiseSelectedRectification.P2ActualWeightedPhysicalRectangle

namespace VPSP.P2ActualPhysicalIntrinsicLimit

open Filter Topology MeasureTheory Set Metric
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSEuclideanLocalGaussianCOV VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression VPSP.P2ActualFullRectangleDCT
open VPSP.P2FullRectangleRescaledDCT VPSP.P2ActualWeightedRectangleDCT
open VPSP.P2LinearProductRescaling VPSP.P2ActualNormalTangentCancellation
open VPSP.P2ActualRectangleTangentCoefficient VPSP.P2RectangleCoefficientFubini
open VPSP.P2ActualBochnerSliceArea VPSP.P2ActualTangentSliceArea

noncomputable section

set_option maxHeartbeats 800000 in
/-- One actual physical rectangle has the full small-noise limit with its
literal intrinsic Hausdorff coefficient, simultaneously for all continuous
tests. Area, cancellation, DCT and COV use exactly the same returned radius. -/
theorem exists_actualPhysicalRectangle_positive_intrinsic_test_limit
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    ∃ r > 0,
      (0 < ∫ z in actualZeroSlice data hclean x '' closedBall p0.snd r,
        actualLiveSliceWeight data prior (fun _ => 1) z ∂(Measure.euclideanHausdorffMeasure n)) ∧
      IntegrableOn (actualLiveSliceWeight data prior (fun _ => 1))
        (actualZeroSlice data hclean x '' closedBall p0.snd r)
        (Measure.euclideanHausdorffMeasure n) ∧
      let C := WithLp.ofLp ⁻¹'
        (closedBall p0.fst r ×ˢ closedBall p0.snd r)
      IsCompact C ∧ MeasurableSet C ∧
      C ⊆ (euclideanRankSelectedProductChart data.forward hf x).target ∧
      (∀ p ∈ C, Xi p =
        (euclideanRankSelectedProductChart data.forward hf x).symm p ∧
        ContDiffAt ℝ 1 Xi p) ∧
      ∀ psi : NSRSAmbient d → ℝ, Continuous psi →
      Tendsto (fun epsilon : ℝ =>
        (∫ z in Xi '' (WithLp.ofLp ⁻¹'
          (closedBall p0.fst r ×ˢ closedBall p0.snd r)),
          psi z * residualGaussianLikelihood data epsilon z ∂mu) / epsilon ^ data.normalRank x)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2) *
          ∫ z in actualZeroSlice data hclean x '' closedBall p0.snd r,
            actualLiveSliceWeight data prior psi z ∂(Measure.euclideanHausdorffMeasure n))) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  let eLp := WithLp.prodContinuousLinearEquiv 2 ℝ
    (fderiv ℝ data.forward x).toLinearMap.range
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
  let eRaw := e.trans eLp
  let haar : ℝ := linearProductHaarFactor eRaw
  obtain ⟨areaCap, hareaCap, harea⟩ := exists_actualTangentCoefficient_eq_hausdorff_integral
    data hclean x howner prior alpha hx
  obtain ⟨cancelCap, hcancelCap, hcancel⟩ :=
    exists_owned_closedTangentBall_actual_cancellation data hclean howner prior alpha hx
  obtain ⟨r, hr, hrcap, hgeom, hall⟩ :=
    exists_actualRectangle_fullNormal_tangent_weighted_integrable_limit_le
      hclean howner prior alpha hx (lt_min hareaCap hcancelCap)
  have hrArea : r ≤ areaCap := hrcap.trans (min_le_left _ _)
  have hrCancel : r ≤ cancelCap := hrcap.trans (min_le_right _ _)
  let C0 := closedBall p0.fst r ×ˢ closedBall p0.snd r
  let C := eLp ⁻¹' C0
  have hcompactC : IsCompact C :=
    (eLp.toHomeomorph.isCompact_preimage).mpr
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hC0 : MeasurableSet C0 := isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet
  have hC : MeasurableSet C := hC0.preimage eLp.continuous.measurable
  have htarget : C ⊆ (euclideanRankSelectedProductChart data.forward hf x).target := by
    intro p hp
    exact (hgeom (WithLp.ofLp p) hp).1
  have hagree : ∀ p ∈ C, Xi p = (euclideanRankSelectedProductChart data.forward hf x).symm p := by
    intro p hp
    exact (hgeom (WithLp.ofLp p) hp).2.1
  have hc1 : ∀ p ∈ C, ContDiffAt ℝ 1 Xi p := by
    intro p hp
    exact (hgeom (WithLp.ofLp p) hp).2.2
  have hcoeff : ∀ psi : NSRSAmbient d → ℝ, Continuous psi →
      haar * actualWeightedRectangleLimit hclean prior x r psi =
        actualTangentCoefficient hclean prior x r psi := by
    intro psi hpsi
    obtain ⟨hint, _⟩ := hall psi hpsi
    let H := fun t => actualRawMultiplier hclean prior x (p0.fst, t) *
      psi (Xi (WithLp.toLp 2 (p0.fst, t)))
    let G := fun p : RawCoordinate data x =>
      Real.exp (-‖fderiv ℝ (actualRawResidual data hclean x) (p0.fst, p.2) (p.1, 0)‖ ^ 2 / 2)
    have hfub : actualWeightedRectangleLimit hclean prior x r psi =
        ∫ t in closedBall p0.snd r, H t *
          (∫ u : (fderiv ℝ data.forward x).toLinearMap.range, G (u, t)) := by
      apply integral_tangent_indicator_eq_iterated volume volume _ isClosed_closedBall.measurableSet H G
      simpa only [Measure.volume_eq_prod] using hint
    show haar * actualWeightedRectangleLimit hclean prior x r psi =
        actualTangentCoefficient hclean prior x r psi
    rw [hfub]
    change haar * (∫ t in closedBall p0.snd r, H t * (∫ u, G (u, t))) =
      (2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2) * _
    rw [← integral_const_mul, ← integral_const_mul]
    apply setIntegral_congr_fun isClosed_closedBall.measurableSet
    intro t ht
    have htcap := closedBall_subset_closedBall hrCancel ht
    have hc := (hcancel t htcap).2.2
    change haar * actualRawMultiplier hclean prior x (p0.fst, t) * (∫ u, G (u, t)) = _ at hc
    change haar * (H t * (∫ u, G (u, t))) = _
    dsimp only [H]
    calc
      _ = (haar * actualRawMultiplier hclean prior x (p0.fst, t) * (∫ u, G (u, t))) *
          psi (Xi (WithLp.toLp 2 (p0.fst, t))) := by ring
      _ = _ := by rw [hc]; ring

  have hscalar : Tendsto (fun epsilon : ℝ => ∫ p : RawCoordinate data x,
      rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
        (actualRawResidual data hclean x) (actualRawMultiplier hclean prior x) epsilon p)
      (𝓝[>] (0 : ℝ)) (𝓝 (actualRectangleLimit hclean prior x r)) := by
    simpa only [actualWeightedRectangleLimit, actualRectangleLimit, mul_one] using
      (hall (fun _ => 1) continuous_const).2
  have hrawpos := (VPSP.P2ActualRectangleLimitPositive.actualRectangleLimit_pos_of_tendsto
    hclean howner prior alpha hx hr (fun p hp => (hgeom p hp).2.2) hscalar).1
  have hhaarpos : 0 < haar := by
    exact_mod_cast linearProductHaarFactor_pos eRaw
  have hmasspos : 0 < (2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2) :=
    Real.rpow_pos_of_pos (mul_pos (by norm_num) Real.pi_pos) _
  have hscalarid := hcoeff (fun _ => 1) continuous_const
  rw [harea r hrArea (fun _ => 1) measurable_const] at hscalarid
  have hscalarraw : actualWeightedRectangleLimit hclean prior x r (fun _ => 1) =
      actualRectangleLimit hclean prior x r := by
    simp only [actualWeightedRectangleLimit, actualRectangleLimit, mul_one]
  rw [hscalarraw] at hscalarid
  have hintrinsicpos : 0 < ∫ z in actualZeroSlice data hclean x '' closedBall p0.snd r,
      actualLiveSliceWeight data prior (fun _ => 1) z
        ∂(Measure.euclideanHausdorffMeasure (Module.finrank ℝ
          (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) := by
    exact (mul_pos_iff_of_pos_left hmasspos).mp (hscalarid ▸ mul_pos hhaarpos hrawpos)
  refine ⟨r, hr, hintrinsicpos, Integrable.of_integral_ne_zero hintrinsicpos.ne',
    hcompactC, hC, htarget, fun p hp => ⟨hagree p hp, hc1 p hp⟩, ?_⟩
  intro psi hpsi
  have hlimit := (hall psi hpsi).2
  have hscaled := hlimit.const_mul haar
  rw [hcoeff psi hpsi, harea r hrArea psi hpsi.measurable] at hscaled
  apply hscaled.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  symm
  let f : RawCoordinate data x → ℝ := fun p =>
    (actualRawMultiplier hclean prior x p * psi (Xi (WithLp.toLp 2 p))) *
      residualGaussianLikelihood data epsilon (Xi (WithLp.toLp 2 p))
  have hcoord (w : NSRSAmbient d) : WithLp.toLp 2 (eRaw w) = e w := rfl
  have hpoint (w : NSRSAmbient d) : f (eRaw w) =
      |(fderiv ℝ (fun v => Xi (e v)) w).det| *
        ((prior.normalizingConstant * data.gaussianWeight (Xi (e w))) *
          (psi (Xi (e w)) * residualGaussianLikelihood data epsilon (Xi (e w)))) := by
    change ((|(fderiv ℝ (fun v => Xi (e v)) (e.symm (WithLp.toLp 2 (eRaw w)))).det| *
      (prior.normalizingConstant * data.gaussianWeight (Xi (WithLp.toLp 2 (eRaw w))))) *
      psi (Xi (WithLp.toLp 2 (eRaw w)))) *
      residualGaussianLikelihood data epsilon (Xi (WithLp.toLp 2 (eRaw w))) = _
    rw [hcoord, ContinuousLinearEquiv.symm_apply_apply]
    ring
  have hcov := integralOn_euclideanLocalInverse_image_test_mul_residualGaussianLikelihood_eq_gaussianCOV
    hclean prior x C hC htarget hagree hc1 psi epsilon
  have hmass : (∫ z in Xi '' C, psi z * residualGaussianLikelihood data epsilon z ∂mu) =
      ∫ w in eRaw ⁻¹' C0, f (eRaw w) := by
    rw [hcov]
    simp_rw [hpoint]
    rfl
  have htransport := setIntegral_preimage_div_noise_pow_eq_indicator
    eRaw p0.fst hepsilon C0 hC0 f
  change (∫ z in Xi '' C, psi z * residualGaussianLikelihood data epsilon z ∂mu) /
    epsilon ^ data.normalRank x = _
  rw [hmass]
  convert htransport using 1
  · rfl
  · simp only [rescaledRectangleIntegrand, rescaledRectangle, f,
      actualRawResidual, residualGaussianLikelihood, NSRSFibreSkeleton.residual,
      P2NormalOnlyAffineRescaling.normalAffine, P2FullRectangleRescaledDCT.normalAffine,
      Measure.volume_eq_prod]
    rfl

set_option maxHeartbeats 800000 in
/-- The positive intrinsic physical rectangle endpoint can additionally obey
an arbitrary positive externally supplied radius cap. This is the composable
same-radius form needed when a later local construction adds a closed-ball
constraint. -/
theorem exists_actualPhysicalRectangle_positive_intrinsic_test_limit_le
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    {cap : ℝ} (hcap : 0 < cap) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    ∃ r > 0, r ≤ cap ∧
      (0 < ∫ z in actualZeroSlice data hclean x '' closedBall p0.snd r,
        actualLiveSliceWeight data prior (fun _ => 1) z ∂(Measure.euclideanHausdorffMeasure n)) ∧
      IntegrableOn (actualLiveSliceWeight data prior (fun _ => 1))
        (actualZeroSlice data hclean x '' closedBall p0.snd r)
        (Measure.euclideanHausdorffMeasure n) ∧
      ∀ psi : NSRSAmbient d → ℝ, Continuous psi →
      Tendsto (fun epsilon : ℝ =>
        (∫ z in Xi '' (WithLp.ofLp ⁻¹'
          (closedBall p0.fst r ×ˢ closedBall p0.snd r)),
          psi z * residualGaussianLikelihood data epsilon z ∂mu) / epsilon ^ data.normalRank x)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2) *
          ∫ z in actualZeroSlice data hclean x '' closedBall p0.snd r,
            actualLiveSliceWeight data prior psi z ∂(Measure.euclideanHausdorffMeasure n))) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  let eLp := WithLp.prodContinuousLinearEquiv 2 ℝ
    (fderiv ℝ data.forward x).toLinearMap.range
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
  let eRaw := e.trans eLp
  let haar : ℝ := linearProductHaarFactor eRaw
  obtain ⟨areaCap, hareaCap, harea⟩ := exists_actualTangentCoefficient_eq_hausdorff_integral
    data hclean x howner prior alpha hx
  obtain ⟨cancelCap, hcancelCap, hcancel⟩ :=
    exists_owned_closedTangentBall_actual_cancellation data hclean howner prior alpha hx
  obtain ⟨r, hr, hrcap, hgeom, hall⟩ :=
    exists_actualRectangle_fullNormal_tangent_weighted_integrable_limit_le
      hclean howner prior alpha hx (lt_min (lt_min hareaCap hcancelCap) hcap)
  have hrArea : r ≤ areaCap := hrcap.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrCancel : r ≤ cancelCap := hrcap.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrCap : r ≤ cap := hrcap.trans (min_le_right _ _)
  let C0 := closedBall p0.fst r ×ˢ closedBall p0.snd r
  let C := eLp ⁻¹' C0
  have hC0 : MeasurableSet C0 := isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet
  have hC : MeasurableSet C := hC0.preimage eLp.continuous.measurable
  have htarget : C ⊆ (euclideanRankSelectedProductChart data.forward hf x).target := by
    intro p hp
    exact (hgeom (WithLp.ofLp p) hp).1
  have hagree : ∀ p ∈ C, Xi p = (euclideanRankSelectedProductChart data.forward hf x).symm p := by
    intro p hp
    exact (hgeom (WithLp.ofLp p) hp).2.1
  have hc1 : ∀ p ∈ C, ContDiffAt ℝ 1 Xi p := by
    intro p hp
    exact (hgeom (WithLp.ofLp p) hp).2.2
  have hcoeff : ∀ psi : NSRSAmbient d → ℝ, Continuous psi →
      haar * actualWeightedRectangleLimit hclean prior x r psi =
        actualTangentCoefficient hclean prior x r psi := by
    intro psi hpsi
    obtain ⟨hint, _⟩ := hall psi hpsi
    let H := fun t => actualRawMultiplier hclean prior x (p0.fst, t) *
      psi (Xi (WithLp.toLp 2 (p0.fst, t)))
    let G := fun p : RawCoordinate data x =>
      Real.exp (-‖fderiv ℝ (actualRawResidual data hclean x) (p0.fst, p.2) (p.1, 0)‖ ^ 2 / 2)
    have hfub : actualWeightedRectangleLimit hclean prior x r psi =
        ∫ t in closedBall p0.snd r, H t *
          (∫ u : (fderiv ℝ data.forward x).toLinearMap.range, G (u, t)) := by
      apply integral_tangent_indicator_eq_iterated volume volume _ isClosed_closedBall.measurableSet H G
      simpa only [Measure.volume_eq_prod] using hint
    show haar * actualWeightedRectangleLimit hclean prior x r psi =
        actualTangentCoefficient hclean prior x r psi
    rw [hfub]
    change haar * (∫ t in closedBall p0.snd r, H t * (∫ u, G (u, t))) =
      (2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2) * _
    rw [← integral_const_mul, ← integral_const_mul]
    apply setIntegral_congr_fun isClosed_closedBall.measurableSet
    intro t ht
    have htcap := closedBall_subset_closedBall hrCancel ht
    have hc := (hcancel t htcap).2.2
    change haar * actualRawMultiplier hclean prior x (p0.fst, t) * (∫ u, G (u, t)) = _ at hc
    change haar * (H t * (∫ u, G (u, t))) = _
    dsimp only [H]
    calc
      _ = (haar * actualRawMultiplier hclean prior x (p0.fst, t) * (∫ u, G (u, t))) *
          psi (Xi (WithLp.toLp 2 (p0.fst, t))) := by ring
      _ = _ := by rw [hc]; ring
  have hscalar : Tendsto (fun epsilon : ℝ => ∫ p : RawCoordinate data x,
      rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
        (actualRawResidual data hclean x) (actualRawMultiplier hclean prior x) epsilon p)
      (𝓝[>] (0 : ℝ)) (𝓝 (actualRectangleLimit hclean prior x r)) := by
    simpa only [actualWeightedRectangleLimit, actualRectangleLimit, mul_one] using
      (hall (fun _ => 1) continuous_const).2
  have hrawpos := (VPSP.P2ActualRectangleLimitPositive.actualRectangleLimit_pos_of_tendsto
    hclean howner prior alpha hx hr (fun p hp => (hgeom p hp).2.2) hscalar).1
  have hhaarpos : 0 < haar := by
    exact_mod_cast linearProductHaarFactor_pos eRaw
  have hmasspos : 0 < (2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2) :=
    Real.rpow_pos_of_pos (mul_pos (by norm_num) Real.pi_pos) _
  have hscalarid := hcoeff (fun _ => 1) continuous_const
  rw [harea r hrArea (fun _ => 1) measurable_const] at hscalarid
  have hscalarraw : actualWeightedRectangleLimit hclean prior x r (fun _ => 1) =
      actualRectangleLimit hclean prior x r := by
    simp only [actualWeightedRectangleLimit, actualRectangleLimit, mul_one]
  rw [hscalarraw] at hscalarid
  have hintrinsicpos : 0 < ∫ z in actualZeroSlice data hclean x '' closedBall p0.snd r,
      actualLiveSliceWeight data prior (fun _ => 1) z
        ∂(Measure.euclideanHausdorffMeasure (Module.finrank ℝ
          (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) := by
    exact (mul_pos_iff_of_pos_left hmasspos).mp (hscalarid ▸ mul_pos hhaarpos hrawpos)
  refine ⟨r, hr, hrCap, hintrinsicpos, Integrable.of_integral_ne_zero hintrinsicpos.ne', ?_⟩
  intro psi hpsi
  have hlimit := (hall psi hpsi).2
  have hscaled := hlimit.const_mul haar
  rw [hcoeff psi hpsi, harea r hrArea psi hpsi.measurable] at hscaled
  apply hscaled.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  symm
  let f : RawCoordinate data x → ℝ := fun p =>
    (actualRawMultiplier hclean prior x p * psi (Xi (WithLp.toLp 2 p))) *
      residualGaussianLikelihood data epsilon (Xi (WithLp.toLp 2 p))
  have hcoord (w : NSRSAmbient d) : WithLp.toLp 2 (eRaw w) = e w := rfl
  have hpoint (w : NSRSAmbient d) : f (eRaw w) =
      |(fderiv ℝ (fun v => Xi (e v)) w).det| *
        ((prior.normalizingConstant * data.gaussianWeight (Xi (e w))) *
          (psi (Xi (e w)) * residualGaussianLikelihood data epsilon (Xi (e w)))) := by
    change ((|(fderiv ℝ (fun v => Xi (e v)) (e.symm (WithLp.toLp 2 (eRaw w)))).det| *
      (prior.normalizingConstant * data.gaussianWeight (Xi (WithLp.toLp 2 (eRaw w))))) *
      psi (Xi (WithLp.toLp 2 (eRaw w)))) *
      residualGaussianLikelihood data epsilon (Xi (WithLp.toLp 2 (eRaw w))) = _
    rw [hcoord, ContinuousLinearEquiv.symm_apply_apply]
    ring
  have hcov := integralOn_euclideanLocalInverse_image_test_mul_residualGaussianLikelihood_eq_gaussianCOV
    hclean prior x C hC htarget hagree hc1 psi epsilon
  have hmass : (∫ z in Xi '' C, psi z * residualGaussianLikelihood data epsilon z ∂mu) =
      ∫ w in eRaw ⁻¹' C0, f (eRaw w) := by
    rw [hcov]
    simp_rw [hpoint]
    rfl
  have htransport := setIntegral_preimage_div_noise_pow_eq_indicator
    eRaw p0.fst hepsilon C0 hC0 f
  change (∫ z in Xi '' C, psi z * residualGaussianLikelihood data epsilon z ∂mu) /
    epsilon ^ data.normalRank x = _
  rw [hmass]
  convert htransport using 1
  · rfl
  · simp only [rescaledRectangleIntegrand, rescaledRectangle, f,
      actualRawResidual, residualGaussianLikelihood, NSRSFibreSkeleton.residual,
      P2NormalOnlyAffineRescaling.normalAffine, P2FullRectangleRescaledDCT.normalAffine,
      Measure.volume_eq_prod]
    rfl

/-- Compatibility wrapper retaining the original intrinsic limit interface. -/
theorem exists_actualPhysicalRectangle_intrinsic_test_limit
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    ∃ r > 0, ∀ psi : NSRSAmbient d → ℝ, Continuous psi →
      Tendsto (fun epsilon : ℝ =>
        (∫ z in Xi '' (WithLp.ofLp ⁻¹'
          (closedBall p0.fst r ×ˢ closedBall p0.snd r)),
          psi z * residualGaussianLikelihood data epsilon z ∂mu) / epsilon ^ data.normalRank x)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2) *
          ∫ z in actualZeroSlice data hclean x '' closedBall p0.snd r,
            actualLiveSliceWeight data prior psi z ∂(Measure.euclideanHausdorffMeasure n))) := by
  obtain ⟨r, hr, _, _, hgeometry⟩ :=
    exists_actualPhysicalRectangle_positive_intrinsic_test_limit hclean howner prior alpha hx
  obtain ⟨_, _, _, _, hlimit⟩ := hgeometry
  exact ⟨r, hr, hlimit⟩

end
end VPSP.P2ActualPhysicalIntrinsicLimit

#print axioms VPSP.P2ActualPhysicalIntrinsicLimit.exists_actualPhysicalRectangle_intrinsic_test_limit
#print axioms VPSP.P2ActualPhysicalIntrinsicLimit.exists_actualPhysicalRectangle_positive_intrinsic_test_limit
#print axioms VPSP.P2ActualPhysicalIntrinsicLimit.exists_actualPhysicalRectangle_positive_intrinsic_test_limit_le
