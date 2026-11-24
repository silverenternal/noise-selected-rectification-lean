import Research.NoiseSelectedRectification.N1N2RawTubeCemeteryPhysicalCOV20260926
import Research.NoiseSelectedRectification.P2LinearProductRescaling
import Research.NoiseSelectedRectification.N1CertifiedAllocationExactPrincipalProducer20260925

/-! The raw cemetery's literal normal-rescaled product integral. -/

namespace VPSP.N1N2RawTubeCemeteryProductTransport20260926

open MeasureTheory Set
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSEuclideanLocalGaussianCOV
open VPSP.P2FullRectangleRescaledDCT
open VPSP.P2LinearProductRescaling
open VPSP.P2ActualFullRectangleDCT
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925
open VPSP.N1N2CertifiedNormalTubeIncidence20260926
open VPSP.N1N2RawTubeCemeteryPhysicalCOV20260926

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]
  (data : NSRSFibreSkeleton d m ι)
  (hclean : HasCleanStratumCompatibility data)
  (howner : HasLocalStratumOwnership data)
  (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
  (hne : data.zeroFibre.Nonempty)
  (A : CertifiedRadiusAnchoredSliceAllocation data hclean)

/-- The unscaled raw coordinate image of the cemetery. -/
def cemeteryUnscaledSource (i : ℕ) (epsilon : ℝ) :
    Set (RawCoordinate data (A.anchored.center i : NSRSAmbient d)) :=
  let x : NSRSAmbient d := A.anchored.center i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  normalAffine p0.fst epsilon ''
    rawTubeCemetery data hclean howner hnonescape hne A i epsilon

theorem measurableSet_cemeteryUnscaledSource_of_continuousOn
    (i : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hcont : ContinuousOn (rawNormalPhysicalPoint data hclean A i epsilon)
      (rawTubeDomain data hclean A i epsilon)) :
    MeasurableSet (cemeteryUnscaledSource data hclean howner hnonescape hne A i epsilon) := by
  let x : NSRSAmbient d := A.anchored.center i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let g : RawCoordinate data x → RawCoordinate data x := normalAffine p0.fst epsilon
  have hgcont : Continuous g := by
    change Continuous (fun p : RawCoordinate data x => (p0.fst + epsilon • p.1, p.2))
    exact (continuous_const.add (continuous_fst.const_smul epsilon)).prodMk continuous_snd
  have hginj : Function.Injective g := by
    intro p q hpq
    have hfst : epsilon • p.1 = epsilon • q.1 := by
      simpa [g, normalAffine] using congrArg Prod.fst hpq
    have hnorm : p.1 = q.1 := by
      have h := congrArg (fun z => epsilon⁻¹ • z) hfst
      simpa [smul_smul, inv_mul_cancel₀ hepsilon.ne'] using h
    exact Prod.ext hnorm (by simpa [g, normalAffine] using congrArg Prod.snd hpq)
  change MeasurableSet (g '' rawTubeCemetery data hclean howner hnonescape hne A i epsilon)
  exact (measurableSet_rawTubeCemetery_of_continuousOn
    data hclean howner hnonescape hne A i epsilon hcont).image_of_continuousOn_injOn
      hgcont.continuousOn (fun _ _ _ _ h => hginj h)

theorem cemeteryUnscaledSource_preimage (i : ℕ) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    normalAffine
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num))
        (A.anchored.center i) (A.anchored.center i)).fst epsilon ⁻¹'
      cemeteryUnscaledSource data hclean howner hnonescape hne A i epsilon =
      rawTubeCemetery data hclean howner hnonescape hne A i epsilon := by
  let x : NSRSAmbient d := A.anchored.center i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  change (normalAffine p0.fst epsilon) ⁻¹' ((normalAffine p0.fst epsilon) '' _) = _
  apply Set.preimage_image_eq _
  intro p q hpq
  have hfst : epsilon • p.1 = epsilon • q.1 := by
    simpa [normalAffine] using congrArg Prod.fst hpq
  have hnorm : p.1 = q.1 := by
    have h := congrArg (fun z => epsilon⁻¹ • z) hfst
    simpa [smul_smul, inv_mul_cancel₀ hepsilon.ne'] using h
  exact Prod.ext hnorm (by simpa [normalAffine] using congrArg Prod.snd hpq)

/-- The ambient Gaussian COV integral is exactly the N1 raw-coordinate
product integral after normal rescaling. The normalization sees only the
normal rank; the Haar factor comes from the actual derivative chart. -/
theorem cemetery_physicalGaussian_eq_rawProduct
    {mu : Measure (NSRSAmbient d)}
    (prior : GaussianPriorCompatibility data mu)
    (i : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hcont : ContinuousOn (rawNormalPhysicalPoint data hclean A i epsilon)
      (rawTubeDomain data hclean A i epsilon))
    (htarget : cemeteryInverseSource data hclean howner hnonescape hne A i epsilon ⊆
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) (A.anchored.center i)).target)
    (hagree : ∀ q ∈ cemeteryInverseSource data hclean howner hnonescape hne A i epsilon,
      euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) (A.anchored.center i) q =
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) (A.anchored.center i)).symm q)
    (hc1 : ∀ q ∈ cemeteryInverseSource data hclean howner hnonescape hne A i epsilon,
      ContDiffAt ℝ 1
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) (A.anchored.center i)) q) :
    let x : NSRSAmbient d := A.anchored.center i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
    (∫ z in rawNormalPhysicalPoint data hclean A i epsilon ''
        rawTubeCemetery data hclean howner hnonescape hne A i epsilon,
        residualGaussianLikelihood data epsilon z ∂mu) /
        epsilon ^ Module.finrank ℝ (fderiv ℝ data.forward x).toLinearMap.range =
      (linearProductHaarFactor eRaw : ℝ) *
        ∫ p in rawTubeCemetery data hclean howner hnonescape hne A i epsilon,
          actualRawMultiplier hclean prior x (normalAffine p0.fst epsilon p) *
            residualGaussianLikelihood data epsilon
              (rawNormalPhysicalPoint data hclean A i epsilon p)
          ∂((volume : Measure _).prod (volume : Measure _)) := by
  let x : NSRSAmbient d := A.anchored.center i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
  let U := cemeteryUnscaledSource data hclean howner hnonescape hne A i epsilon
  let B := rawTubeCemetery data hclean howner hnonescape hne A i epsilon
  let f : RawCoordinate data x → ℝ := fun p =>
    actualRawMultiplier hclean prior x p *
      residualGaussianLikelihood data epsilon (Xi (WithLp.toLp 2 p))
  have hU : MeasurableSet U :=
    measurableSet_cemeteryUnscaledSource_of_continuousOn
      data hclean howner hnonescape hne A i hepsilon hcont
  have hsource : cemeteryInverseSource data hclean howner hnonescape hne A i epsilon =
      (WithLp.toLp 2) '' U := by
    change (fun p => WithLp.toLp 2 (normalAffine p0.fst epsilon p)) '' B =
      (WithLp.toLp 2) '' (normalAffine p0.fst epsilon '' B)
    rw [image_image]
  have hpre : e ⁻¹' cemeteryInverseSource data hclean howner hnonescape hne A i epsilon =
      eRaw ⁻¹' U := by
    ext w
    simp only [hsource, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨p, hp, heq⟩
      have hp' : p = eRaw w := by
        apply WithLp.toLp_injective 2
        simpa [eRaw] using heq
      simpa [hp'] using hp
    · intro hw
      refine ⟨eRaw w, hw, ?_⟩
      simp [eRaw]
  have hphysical := (cemetery_physical_measurable_and_gaussianCOV
    data hclean howner hnonescape hne A prior i hepsilon hcont htarget hagree hc1).2
  dsimp only at hphysical ⊢
  rw [hphysical, hpre]
  have hfactor : (∫ w in eRaw ⁻¹' U,
      |(fderiv ℝ (fun v => Xi (e v)) w).det| *
        ((prior.normalizingConstant * data.gaussianWeight (Xi (e w))) *
          residualGaussianLikelihood data epsilon (Xi (e w)))) =
      ∫ w in eRaw ⁻¹' U, f (eRaw w) := by
    congr 1
    funext w
    simp [f, actualRawMultiplier, eRaw, e, Xi, mul_assoc]
  rw [hfactor]
  have htransport := setIntegral_preimage_div_noise_pow_eq_indicator
    eRaw p0.fst hepsilon U hU f
  rw [htransport]
  congr 1
  change (∫ p, (normalAffine p0.fst epsilon ⁻¹' U).indicator
      (fun p => f (normalAffine p0.fst epsilon p)) p
      ∂((volume : Measure _).prod (volume : Measure _))) = _
  rw [cemeteryUnscaledSource_preimage data hclean howner hnonescape hne A i hepsilon]
  rw [integral_indicator (measurableSet_rawTubeCemetery_of_continuousOn
    data hclean howner hnonescape hne A i epsilon hcont)]
  rfl

/-- On the literal cemetery the N1 rectangle indicator is one, and its
absolute-value integrand is the Gaussian COV density after rescaling. -/
theorem cemetery_rawIntegrand_eq_norm_rescaled
    {mu : Measure (NSRSAmbient d)}
    (prior : GaussianPriorCompatibility data mu)
    (i : ℕ) {epsilon : ℝ} (_hepsilon : 0 < epsilon)
    {p : RawCoordinate data (A.anchored.center i : NSRSAmbient d)}
    (hp : p ∈ rawTubeCemetery data hclean howner hnonescape hne A i epsilon) :
    let x : NSRSAmbient d := A.anchored.center i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    actualRawMultiplier hclean prior x (normalAffine p0.fst epsilon p) *
      residualGaussianLikelihood data epsilon
        (rawNormalPhysicalPoint data hclean A i epsilon p) =
      ‖rescaledRectangleIntegrand p0.fst (A.radius i)
        (Metric.closedBall p0.snd (A.radius i))
        (actualRawResidual data hclean x)
        (actualRawMultiplier hclean prior x) epsilon p‖ := by
  let x : NSRSAmbient d := A.anchored.center i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  have hpRect : p ∈ rescaledRectangle p0.fst (A.radius i)
      (Metric.closedBall p0.snd (A.radius i)) epsilon := by
    exact ⟨hp.1.1, A.tangent_subset i hp.1.2⟩
  have hH : 0 ≤ actualRawMultiplier hclean prior x (normalAffine p0.fst epsilon p) := by
    unfold actualRawMultiplier
    exact mul_nonneg (abs_nonneg _) (prior.density_nonneg _)
  dsimp only
  change _ = |(rescaledRectangle p0.fst (A.radius i)
    (Metric.closedBall p0.snd (A.radius i)) epsilon).indicator
      (fun q => actualRawMultiplier hclean prior x (normalAffine p0.fst epsilon q) *
        Real.exp (-‖actualRawResidual data hclean x (normalAffine p0.fst epsilon q)‖ ^ 2 /
          (2 * epsilon ^ 2))) p|
  rw [Set.indicator_of_mem hpRect]
  rw [abs_of_nonneg (mul_nonneg hH (Real.exp_nonneg _))]
  rfl

/-- A same-domain physical-to-N1 identity with normal Lebesgue times the
actual tangent Hausdorff measure. The tangent dimension is explicit because
the bare anchored allocation does not retain an owner label. -/
theorem cemetery_physicalGaussian_eq_rawHausdorffIntegral
    {mu : Measure (NSRSAmbient d)}
    (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ) (alpha : ι) (i : ℕ)
    (hdim : stratumDim alpha = Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward
        (A.anchored.center i : NSRSAmbient d))
        (A.anchored.center i : NSRSAmbient d)).toLinearMap.ker)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hcont : ContinuousOn (rawNormalPhysicalPoint data hclean A i epsilon)
      (rawTubeDomain data hclean A i epsilon))
    (htarget : cemeteryInverseSource data hclean howner hnonescape hne A i epsilon ⊆
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) (A.anchored.center i)).target)
    (hagree : ∀ q ∈ cemeteryInverseSource data hclean howner hnonescape hne A i epsilon,
      euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) (A.anchored.center i) q =
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) (A.anchored.center i)).symm q)
    (hc1 : ∀ q ∈ cemeteryInverseSource data hclean howner hnonescape hne A i epsilon,
      ContDiffAt ℝ 1
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) (A.anchored.center i)) q) :
    let x : NSRSAmbient d := A.anchored.center i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
    (∫ z in rawNormalPhysicalPoint data hclean A i epsilon ''
        rawTubeCemetery data hclean howner hnonescape hne A i epsilon,
        residualGaussianLikelihood data epsilon z ∂mu) /
        epsilon ^ Module.finrank ℝ (fderiv ℝ data.forward x).toLinearMap.range =
      (linearProductHaarFactor eRaw : ℝ) *
        ∫ p in rawTubeCemetery data hclean howner hnonescape hne A i epsilon,
          ‖rescaledRectangleIntegrand p0.fst (A.radius i)
            (Metric.closedBall p0.snd (A.radius i))
            (actualRawResidual data hclean x)
            (actualRawMultiplier hclean prior x) epsilon p‖
          ∂((volume : Measure (fderiv ℝ data.forward x).toLinearMap.range).prod
            (Measure.euclideanHausdorffMeasure (stratumDim alpha))) := by
  let x : NSRSAmbient d := A.anchored.center i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
  have hB : MeasurableSet
      (rawTubeCemetery data hclean howner hnonescape hne A i epsilon) :=
    measurableSet_rawTubeCemetery_of_continuousOn
      data hclean howner hnonescape hne A i epsilon hcont
  have hbase := cemetery_physicalGaussian_eq_rawProduct
    data hclean howner hnonescape hne A prior i hepsilon hcont htarget hagree hc1
  dsimp only at hbase ⊢
  rw [hdim, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  rw [hbase]
  congr 1
  apply setIntegral_congr_fun hB
  intro p hp
  exact cemetery_rawIntegrand_eq_norm_rescaled
    data hclean howner hnonescape hne A prior i hepsilon hp

end
end VPSP.N1N2RawTubeCemeteryProductTransport20260926

#print axioms VPSP.N1N2RawTubeCemeteryProductTransport20260926.measurableSet_cemeteryUnscaledSource_of_continuousOn
#print axioms VPSP.N1N2RawTubeCemeteryProductTransport20260926.cemeteryUnscaledSource_preimage
#print axioms VPSP.N1N2RawTubeCemeteryProductTransport20260926.cemetery_physicalGaussian_eq_rawProduct
#print axioms VPSP.N1N2RawTubeCemeteryProductTransport20260926.cemetery_rawIntegrand_eq_norm_rescaled
#print axioms VPSP.N1N2RawTubeCemeteryProductTransport20260926.cemetery_physicalGaussian_eq_rawHausdorffIntegral
