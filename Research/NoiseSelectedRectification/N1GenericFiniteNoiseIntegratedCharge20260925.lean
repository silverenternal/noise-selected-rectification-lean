import Research.NoiseSelectedRectification.N1GenericRelativeNormalMultiplierClosure20260925
import Research.NoiseSelectedRectification.P2LinearNormalGaussianMass
import Research.NoiseSelectedRectification.N1CertifiedAllocationExactPrincipalProducer20260925

/-!
# Integrated finite-noise charge on the strengthened rectangle

The relative-multiplier closure gives a pointwise standard-Gaussian bound
on the literal rescaled rectangle integrand.  This file integrates that
bound in the *same* normal coordinate.  The resulting constant is the exact
finite-dimensional standard-Gaussian mass; no auxiliary envelope, chart, or
radius is introduced.
-/

namespace VPSP.N1GenericFiniteNoiseIntegratedCharge20260925

set_option maxHeartbeats 3000000
open scoped ENNReal

open MeasureTheory Set Metric
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P1RectangularNormalGram
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSPivotNormalScale
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2LinearProductRescaling
open VPSP.P2FullRectangleRescaledDCT
open VPSP.P2ActualFullRectangleDCT
open VPSP.P2ActualInverseTangentJacobian
open VPSP.P2ActualTangentSliceArea
open VPSP.N1GenericClosedGridDerivativeOscillation20260925
open VPSP.N1GenericRelativeNormalMultiplierClosure20260925
open VPSP.P2LinearNormalGaussianMass
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925
open VPSP.N1CertifiedAllocationFiniteNoiseReassembly20260925
open VPSP.N1CertifiedAllocationExactPrincipalProducer20260925
open VPSP.N1GenericActualZeroSliceGqCharge20260925

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- At every point of a strengthened rectangle the literal raw multiplier
is continuous.  This is the measurability input needed to integrate the
pointwise finite-noise estimate on a fixed tangent slice. -/
theorem continuousAt_actualRawMultiplier_of_strengthenedGeometry
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (x : NSRSAmbient d) {r : ℝ}
    (hgeom : HasStrengthenedInverseRectangleGeometry hclean x r)
    (p : RawCoordinate data x)
    (hp : p ∈ closedBall
        (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).fst r ×ˢ
      closedBall
        (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).snd r) :
    ContinuousAt (actualRawMultiplier hclean prior x) p := by
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let phi : NSRSAmbient d → NSRSAmbient d := fun w => Xi (e w)
  have hXi : ContDiffAt ℝ 1 Xi (WithLp.toLp 2 p) := (hgeom p hp).2.2.1
  have hphi : ContDiffAt ℝ 1 phi (e.symm (WithLp.toLp 2 p)) := by
    have hh : ContDiffAt ℝ 1 Xi (e (e.symm (WithLp.toLp 2 p))) := by
      simpa using hXi
    exact hh.comp _ e.contDiff.contDiffAt
  have hcoord : Continuous (fun q : RawCoordinate data x =>
      e.symm (WithLp.toLp 2 q)) :=
    e.symm.continuous.comp
      (WithLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).continuous
  have houter : ContinuousAt
      (fun w : NSRSAmbient d => |(fderiv ℝ phi w).det|)
      (e.symm (WithLp.toLp 2 p)) :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      (hphi.continuousAt_fderiv (by norm_num))).abs
  have hdet : ContinuousAt
      (fun q : RawCoordinate data x =>
        |(fderiv ℝ phi (e.symm (WithLp.toLp 2 q))).det|) p := by
    change ContinuousAt
      ((fun w : NSRSAmbient d => |(fderiv ℝ phi w).det|) ∘
        fun q : RawCoordinate data x => e.symm (WithLp.toLp 2 q)) p
    exact (houter.comp e.symm.continuous.continuousAt).comp
      (WithLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).continuous.continuousAt
  have hweight : ContinuousAt
      (fun q : RawCoordinate data x =>
        prior.normalizingConstant *
          data.gaussianWeight (Xi (WithLp.toLp 2 q))) p := by
    change ContinuousAt
      ((fun z : NSRSAmbient d => prior.normalizingConstant * data.gaussianWeight z) ∘
        Xi ∘ WithLp.toLp 2) p
    exact prior.continuous_gaussianDensity.continuousAt.comp
      (hXi.continuousAt.comp
        (WithLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).continuous.continuousAt)
  change ContinuousAt
    (fun q : RawCoordinate data x =>
      |(fderiv ℝ phi (e.symm (WithLp.toLp 2 q))).det| *
        (prior.normalizingConstant *
          data.gaussianWeight (Xi (WithLp.toLp 2 q)))) p
  exact hdet.mul hweight

/-- The fixed-tangent normal section of the literal finite-noise integrand
is strongly measurable.  The proof uses only the strengthened geometry on
the same rectangle. -/
theorem aestronglyMeasurable_normalSection
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (x : NSRSAmbient d) {r epsilon : ℝ}
    (hgeom : HasStrengthenedInverseRectangleGeometry hclean x r)
    (t : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (ht : t ∈ closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd r) :
    AEStronglyMeasurable
      (fun u : (fderiv ℝ data.forward x).toLinearMap.range =>
        rescaledRectangleIntegrand
          (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) x x).fst r
          (closedBall
            (euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) x x).snd r)
          (actualRawResidual data hclean x)
          (actualRawMultiplier hclean prior x) epsilon (u, t)) volume := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let S : Set (fderiv ℝ data.forward x).toLinearMap.range :=
    {u | p0.fst + epsilon • u ∈ closedBall p0.fst r}
  have hnormal : Continuous
      (fun u : (fderiv ℝ data.forward x).toLinearMap.range =>
        normalAffine p0.fst epsilon (u, t)) := by
    exact (continuous_const.add (continuous_id.const_smul epsilon)).prodMk continuous_const
  have hS : MeasurableSet S := by
    exact (isClosed_closedBall.preimage
      (continuous_const.add (continuous_id.const_smul epsilon))).measurableSet
  rw [show (fun u : (fderiv ℝ data.forward x).toLinearMap.range =>
      rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
        (actualRawResidual data hclean x)
        (actualRawMultiplier hclean prior x) epsilon (u, t)) =
      S.indicator (fun u =>
        actualRawMultiplier hclean prior x (normalAffine p0.fst epsilon (u, t)) *
          Real.exp (-‖actualRawResidual data hclean x
            (normalAffine p0.fst epsilon (u, t))‖ ^ 2 /
              (2 * epsilon ^ 2))) by
        funext u
        by_cases hu : u ∈ S
        · have hmem : (u, t) ∈ rescaledRectangle p0.fst r
              (closedBall p0.snd r) epsilon := ⟨hu, ht⟩
          simp only [rescaledRectangleIntegrand, indicator_of_mem hmem,
            indicator_of_mem hu]
        · have hmem : (u, t) ∉ rescaledRectangle p0.fst r
              (closedBall p0.snd r) epsilon := fun h => hu h.1
          simp only [rescaledRectangleIntegrand, indicator_of_notMem hmem,
            indicator_of_notMem hu]
    ]
  apply (aestronglyMeasurable_indicator_iff hS).2
  apply ContinuousOn.aestronglyMeasurable
  · intro u hu
    have hq : normalAffine p0.fst epsilon (u, t) ∈
        closedBall p0.fst r ×ˢ closedBall p0.snd r := ⟨hu, ht⟩
    have hmul := continuousAt_actualRawMultiplier_of_strengthenedGeometry
      hclean prior x hgeom _ hq
    have hXi := (hgeom _ hq).2.2.1
    have hrawXi : ContinuousAt
        (fun p : RawCoordinate data x =>
          euclideanRankSelectedProductCoordinateLocalInverse data.forward
            (hclean.1.of_le (by norm_num)) x (WithLp.toLp 2 p))
        (normalAffine p0.fst epsilon (u, t)) := by
      exact hXi.continuousAt.comp
        (WithLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).continuous.continuousAt
    have hres : ContinuousAt (actualRawResidual data hclean x)
        (normalAffine p0.fst epsilon (u, t)) := by
      exact (hclean.1.continuous.sub continuous_const).continuousAt.comp hrawXi
    have hmul' : ContinuousAt
        (fun v => actualRawMultiplier hclean prior x
          (normalAffine p0.fst epsilon (v, t))) u := by
      change ContinuousAt
        (actualRawMultiplier hclean prior x ∘
          fun v => normalAffine p0.fst epsilon (v, t)) u
      exact hmul.comp_of_eq hnormal.continuousAt rfl
    have hres' : ContinuousAt
        (fun v => actualRawResidual data hclean x
          (normalAffine p0.fst epsilon (v, t))) u := by
      change ContinuousAt
        (actualRawResidual data hclean x ∘
          fun v => normalAffine p0.fst epsilon (v, t)) u
      exact hres.comp_of_eq hnormal.continuousAt rfl
    exact hmul'.mul
      (Real.continuous_exp.continuousAt.comp
        ((hres'.norm.pow 2).neg.div_const _)) |>.continuousWithinAt
  · exact hS

/-- Normal-coordinate integration of the literal finite-noise density.  The
right side is the zero-slice principal-charge density multiplied by the
exact standard-Gaussian mass in the derivative range. -/
theorem integral_haar_mul_norm_rescaledIntegrand_le_principalCharge
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (I : Finset (Fin m)) (hxI : x ∈ normalPivotCell data.forward I)
    {r epsilon : ℝ} (hr : 0 ≤ r) (hepsilon : 0 < epsilon)
    (hgeom : HasStrengthenedInverseRectangleGeometry hclean x r)
    (t : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (ht : t ∈ closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd r)
    (hzstratum : actualZeroSlice data hclean x t ∈ data.stratum alpha) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    let z0 := actualZeroSlice data hclean x t
    let sigma := gluedPivotDerivativeCramerScale data.forward x
    let M := ‖fderiv ℝ data.forward x‖ + sigma / 2 + 1
    let rho := closedGridDerivativeStrengthenedUsableRadius data hclean.1 x
    let Crel := (M / (sigma / 4)) ^ Module.finrank ℝ (NSRSAmbient d) *
      Real.exp ((‖x‖ + rho) ^ 2 / 2)
    let F := fderiv ℝ data.forward z0
    let c := sigma / 2
    let U := ‖canonicalNormalRestriction F‖ ^
      Module.finrank ℝ (canonicalNormalSpace F)
    let D := U / c ^ Module.finrank ℝ (submersionNormalSpace data.forward x)
    ∫ u : (fderiv ℝ data.forward x).toLinearMap.range,
      (linearProductHaarFactor
        (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
        ‖rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
          (actualRawResidual data hclean x)
          (actualRawMultiplier hclean prior x) epsilon (u, t)‖ ≤
      Crel * (D * prior.normalizingConstant *
        (normalGramFactor (actualTangentMap data hclean x (p0.fst, t)) *
          (data.gaussianWeight z0 / data.normalGram z0))) *
        (2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2) := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let z0 := actualZeroSlice data hclean x t
  let sigma := gluedPivotDerivativeCramerScale data.forward x
  let M := ‖fderiv ℝ data.forward x‖ + sigma / 2 + 1
  let rho := closedGridDerivativeStrengthenedUsableRadius data hclean.1 x
  let Crel := (M / (sigma / 4)) ^ Module.finrank ℝ (NSRSAmbient d) *
    Real.exp ((‖x‖ + rho) ^ 2 / 2)
  let F := fderiv ℝ data.forward z0
  let c := sigma / 2
  let U := ‖canonicalNormalRestriction F‖ ^ Module.finrank ℝ (canonicalNormalSpace F)
  let D := U / c ^ Module.finrank ℝ (submersionNormalSpace data.forward x)
  let K := Crel * (D * prior.normalizingConstant *
    (normalGramFactor (actualTangentMap data hclean x (p0.fst, t)) *
      (data.gaussianWeight z0 / data.normalGram z0)))
  let g : (fderiv ℝ data.forward x).toLinearMap.range → ℝ := fun u =>
    Real.exp (-‖u‖ ^ 2 / 2)
  have hg : Integrable g volume := by
    simpa [g] using (integrable_gaussian_injective
      (ContinuousLinearMap.id ℝ (fderiv ℝ data.forward x).toLinearMap.range)
      Function.injective_id)
  have hK : 0 ≤ K := by
    have hsigma : 0 < sigma := gluedPivotDerivativeCramerScale_pos data.forward x
    have hCrel : 0 ≤ Crel := by
      dsimp [Crel, M]
      exact mul_nonneg
        (pow_nonneg (div_nonneg (by positivity) (by positivity)) _)
        (Real.exp_nonneg _)
    have hD : 0 ≤ D := by
      dsimp [D, U, c]
      apply div_nonneg
      · exact pow_nonneg (norm_nonneg (canonicalNormalRestriction F)) _
      · exact pow_nonneg (by positivity) _
    have hJt : 0 ≤ normalGramFactor
        (actualTangentMap data hclean x (p0.fst, t)) := normalGramFactor_nonneg _
    have hJf : 0 < data.normalGram z0 :=
      VPSP.P2NSRSNormalGramBase.normalGram_pos_on_stratum data alpha hzstratum
    have hw : 0 ≤ data.gaussianWeight z0 := (Real.exp_pos _).le
    dsimp [K]
    exact mul_nonneg hCrel (mul_nonneg
      (mul_nonneg hD prior.normalizingConstant_pos.le)
      (mul_nonneg hJt (div_nonneg hw hJf.le)))
  have hmajor : Integrable (fun u => K * g u) volume := hg.const_mul K
  have hmeas := aestronglyMeasurable_normalSection
    (epsilon := epsilon) hclean prior x hgeom t ht
  have hhaar : 0 ≤ (linearProductHaarFactor
      (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) := by
    exact_mod_cast (linearProductHaarFactor_pos
      (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _))).le
  have hlhs : Integrable (fun u : (fderiv ℝ data.forward x).toLinearMap.range =>
      (linearProductHaarFactor
        (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
        ‖rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
          (actualRawResidual data hclean x)
          (actualRawMultiplier hclean prior x) epsilon (u, t)‖) volume := by
    apply hmajor.mono'
    · exact (hmeas.norm.const_mul _)
    · apply ae_of_all
      intro u
      rw [Real.norm_of_nonneg (mul_nonneg hhaar (norm_nonneg _))]
      exact haar_mul_norm_rescaledIntegrand_le_principalCharge_of_strengthenedGeometry
        hclean prior alpha hx I hxI hr hepsilon hgeom (u, t) ht hzstratum
  calc
    (∫ u : (fderiv ℝ data.forward x).toLinearMap.range,
      (linearProductHaarFactor
        (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
        ‖rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
          (actualRawResidual data hclean x)
          (actualRawMultiplier hclean prior x) epsilon (u, t)‖) ≤
        ∫ u, K * g u := by
          apply integral_mono hlhs hmajor
          intro u
          exact haar_mul_norm_rescaledIntegrand_le_principalCharge_of_strengthenedGeometry
            hclean prior alpha hx I hxI hr hepsilon hgeom (u, t) ht hzstratum
    _ = K * (2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2) := by
      rw [integral_const_mul]
      have hgauss := integral_standardGaussian
        (U := (fderiv ℝ data.forward x).toLinearMap.range)
      change (∫ u : (fderiv ℝ data.forward x).toLinearMap.range,
        Real.exp (-‖u‖ ^ 2 / 2)) =
          (2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2) at hgauss
      exact congrArg (fun q => K * q) hgauss
    _ = _ := by rfl

/-- The centre/tangent dependent factor left after exact integration of the
standard normal Gaussian.  Keeping it explicit exposes the sole uniformity
obligation needed by the countable allocation consumer. -/
def integratedFiniteNoiseFactor
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (x : NSRSAmbient d)
    (t : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) : ℝ≥0∞ :=
  let z0 := actualZeroSlice data hclean x t
  let sigma := gluedPivotDerivativeCramerScale data.forward x
  let M := ‖fderiv ℝ data.forward x‖ + sigma / 2 + 1
  let rho := closedGridDerivativeStrengthenedUsableRadius data hclean.1 x
  let Crel := (M / (sigma / 4)) ^ Module.finrank ℝ (NSRSAmbient d) *
    Real.exp ((‖x‖ + rho) ^ 2 / 2)
  let F := fderiv ℝ data.forward z0
  let c := sigma / 2
  let U := ‖canonicalNormalRestriction F‖ ^ Module.finrank ℝ (canonicalNormalSpace F)
  let D := U / c ^ Module.finrank ℝ (submersionNormalSpace data.forward x)
  ENNReal.ofReal (Crel * D * prior.normalizingConstant) *
    ENNReal.ofReal ((2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2))

/-- ENNReal form of the fixed-tangent normal integration theorem, aligned
exactly with `actualZeroSlicePrincipalChargeIntegrand`. -/
theorem lintegral_normalSection_le_factor_mul_principalCharge
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (I : Finset (Fin m)) (hxI : x ∈ normalPivotCell data.forward I)
    {r epsilon : ℝ} (hr : 0 ≤ r) (hepsilon : 0 < epsilon)
    (hgeom : HasStrengthenedInverseRectangleGeometry hclean x r)
    (t : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (ht : t ∈ closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd r)
    (hzstratum : actualZeroSlice data hclean x t ∈ data.stratum alpha) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    (∫⁻ u : (fderiv ℝ data.forward x).toLinearMap.range,
      ENNReal.ofReal
        ((linearProductHaarFactor
          (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
          ‖rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
            (actualRawResidual data hclean x)
            (actualRawMultiplier hclean prior x) epsilon (u, t)‖)) ≤
      integratedFiniteNoiseFactor hclean prior x t *
        actualZeroSlicePrincipalChargeIntegrand data hclean x t := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let z0 := actualZeroSlice data hclean x t
  let sigma := gluedPivotDerivativeCramerScale data.forward x
  let M := ‖fderiv ℝ data.forward x‖ + sigma / 2 + 1
  let rho := closedGridDerivativeStrengthenedUsableRadius data hclean.1 x
  let Crel := (M / (sigma / 4)) ^ Module.finrank ℝ (NSRSAmbient d) *
    Real.exp ((‖x‖ + rho) ^ 2 / 2)
  let F := fderiv ℝ data.forward z0
  let c := sigma / 2
  let U := ‖canonicalNormalRestriction F‖ ^ Module.finrank ℝ (canonicalNormalSpace F)
  let D := U / c ^ Module.finrank ℝ (submersionNormalSpace data.forward x)
  let J := normalGramFactor (actualTangentMap data hclean x (p0.fst, t))
  let W := data.gaussianWeight z0 / data.normalGram z0
  let A := Crel * D * prior.normalizingConstant
  let G := (2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2)
  have hCrel : 0 ≤ Crel := by
    dsimp [Crel]
    apply mul_nonneg
    · apply pow_nonneg
      apply div_nonneg
      · dsimp [M, sigma]
        have hs := (gluedPivotDerivativeCramerScale_pos data.forward x).le
        linarith [norm_nonneg (fderiv ℝ data.forward x)]
      · exact (div_pos (gluedPivotDerivativeCramerScale_pos _ _) (by norm_num)).le
    · exact Real.exp_nonneg _
  have hD : 0 ≤ D := by
    dsimp [D, U, c]
    apply div_nonneg
    · exact pow_nonneg (norm_nonneg (canonicalNormalRestriction F)) _
    · exact pow_nonneg
        (div_nonneg (gluedPivotDerivativeCramerScale_pos data.forward x).le (by norm_num)) _
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hCrel hD)
    prior.normalizingConstant_pos.le
  have hJ : 0 ≤ J := normalGramFactor_nonneg _
  have hnormal : 0 < data.normalGram z0 :=
    VPSP.P2NSRSNormalGramBase.normalGram_pos_on_stratum data alpha hzstratum
  have hW : 0 ≤ W := div_nonneg (Real.exp_pos _).le hnormal.le
  have hG : 0 ≤ G := Real.rpow_nonneg (by positivity) _
  have hpoint (u : (fderiv ℝ data.forward x).toLinearMap.range) :
      ENNReal.ofReal
        ((linearProductHaarFactor
          (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
          ‖rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
            (actualRawResidual data hclean x)
            (actualRawMultiplier hclean prior x) epsilon (u, t)‖) ≤
        ENNReal.ofReal (A * (J * W) * Real.exp (-‖u‖ ^ 2 / 2)) := by
    apply ENNReal.ofReal_le_ofReal
    have h :=
      haar_mul_norm_rescaledIntegrand_le_principalCharge_of_strengthenedGeometry
        hclean prior alpha hx I hxI hr hepsilon hgeom (u, t) ht hzstratum
    change _ ≤ A * (J * W) * Real.exp (-‖u‖ ^ 2 / 2)
    convert h using 1 <;> dsimp [A, J, W, Crel, D, U, c, M, rho, sigma, F, z0, p0, e] <;> ring
  calc
    (∫⁻ u : (fderiv ℝ data.forward x).toLinearMap.range,
      ENNReal.ofReal
        ((linearProductHaarFactor
          (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
          ‖rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
            (actualRawResidual data hclean x)
            (actualRawMultiplier hclean prior x) epsilon (u, t)‖)) ≤
      ∫⁻ u, ENNReal.ofReal (A * (J * W) * Real.exp (-‖u‖ ^ 2 / 2)) :=
        lintegral_mono hpoint
    _ = ENNReal.ofReal A * (ENNReal.ofReal J * ENNReal.ofReal W) *
        ENNReal.ofReal G := by
      simp_rw [ENNReal.ofReal_mul (mul_nonneg hA (mul_nonneg hJ hW))]
      rw [lintegral_const_mul]
      · rw [← ofReal_integral_eq_lintegral_ofReal]
        · rw [integral_standardGaussian]
          rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_mul hJ]
          rfl
        · simpa using (integrable_gaussian_injective
            (ContinuousLinearMap.id ℝ (fderiv ℝ data.forward x).toLinearMap.range)
            Function.injective_id)
        · exact ae_of_all _ fun _ => Real.exp_nonneg _
      · exact (Real.continuous_exp.comp
          ((continuous_norm.pow 2).neg.div_const 2)).measurable.ennreal_ofReal
    _ = integratedFiniteNoiseFactor hclean prior x t *
        actualZeroSlicePrincipalChargeIntegrand data hclean x t := by
      change ENNReal.ofReal A * (ENNReal.ofReal J * ENNReal.ofReal W) *
        ENNReal.ofReal G =
          (ENNReal.ofReal A * ENNReal.ofReal G) *
            (ENNReal.ofReal J * ENNReal.ofReal W)
      ac_rfl

/-- Literal normal/tangent finite-noise mass of one cell, using the same
normal Lebesgue coordinate and tangent Hausdorff measure as the certified
principal-charge producer. -/
def finiteNoiseCellMass
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ) (alpha : ι) (x : NSRSAmbient d)
    (r epsilon : ℝ)
    (cell : Set
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) : ℝ≥0∞ :=
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  ∫⁻ t in cell,
    (∫⁻ u : (fderiv ℝ data.forward x).toLinearMap.range,
      ENNReal.ofReal
        ((linearProductHaarFactor
          (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
          ‖rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
            (actualRawResidual data hclean x)
            (actualRawMultiplier hclean prior x) epsilon (u, t)‖) ∂volume)
    ∂Measure.euclideanHausdorffMeasure (stratumDim alpha)

/-- Exact tangent-cell integration middleware.  A finite uniform bound for
the explicit local factor turns the fixed-tangent theorem into the precise
principal-charge inequality consumed by the certified allocation API. -/
theorem finiteNoiseCellMass_le_mul_principalCharge
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ) (alpha : ι) {x : NSRSAmbient d}
    (hx : x ∈ data.stratum alpha)
    (I : Finset (Fin m)) (hxI : x ∈ normalPivotCell data.forward I)
    {r epsilon : ℝ} (hr : 0 ≤ r) (hepsilon : 0 < epsilon)
    (hgeom : HasStrengthenedInverseRectangleGeometry hclean x r)
    (cell : Set
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (hcell : MeasurableSet cell)
    (hcellsub : cell ⊆ closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd r)
    (howned : ∀ t ∈ cell,
      actualZeroSlice data hclean x t ∈ data.stratum alpha)
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (huniform : ∀ t ∈ cell, integratedFiniteNoiseFactor hclean prior x t ≤ C) :
    finiteNoiseCellMass hclean prior stratumDim alpha x r epsilon cell ≤
      C * (∫⁻ t in cell,
        actualZeroSlicePrincipalChargeIntegrand data hclean x t
        ∂Measure.euclideanHausdorffMeasure (stratumDim alpha)) := by
  let ν : Measure
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker :=
    Measure.euclideanHausdorffMeasure (stratumDim alpha)
  unfold finiteNoiseCellMass
  dsimp only
  calc
    (∫⁻ t in cell,
      (∫⁻ u : (fderiv ℝ data.forward x).toLinearMap.range,
        ENNReal.ofReal
          ((linearProductHaarFactor
            ((euclideanRankSelectedProductDerivativeEquiv data.forward
              (hclean.1.of_le (by norm_num)) x).trans
              (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
            ‖rescaledRectangleIntegrand
              (euclideanRankSelectedProductCoordinate data.forward
                (hclean.1.of_le (by norm_num)) x x).fst r
              (closedBall
                (euclideanRankSelectedProductCoordinate data.forward
                  (hclean.1.of_le (by norm_num)) x x).snd r)
              (actualRawResidual data hclean x)
              (actualRawMultiplier hclean prior x) epsilon (u, t)‖) ∂volume) ∂ν) ≤
      ∫⁻ t in cell, C * actualZeroSlicePrincipalChargeIntegrand data hclean x t ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hcell] with t ht
        calc
          (∫⁻ u : (fderiv ℝ data.forward x).toLinearMap.range,
            ENNReal.ofReal
              ((linearProductHaarFactor
                ((euclideanRankSelectedProductDerivativeEquiv data.forward
                  (hclean.1.of_le (by norm_num)) x).trans
                  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
                ‖rescaledRectangleIntegrand
                  (euclideanRankSelectedProductCoordinate data.forward
                    (hclean.1.of_le (by norm_num)) x x).fst r
                  (closedBall
                    (euclideanRankSelectedProductCoordinate data.forward
                      (hclean.1.of_le (by norm_num)) x x).snd r)
                  (actualRawResidual data hclean x)
                  (actualRawMultiplier hclean prior x) epsilon (u, t)‖)) ≤
              integratedFiniteNoiseFactor hclean prior x t *
                actualZeroSlicePrincipalChargeIntegrand data hclean x t :=
            lintegral_normalSection_le_factor_mul_principalCharge
              hclean prior alpha hx I hxI hr hepsilon hgeom t
                (hcellsub ht) (howned t ht)
          _ ≤ C * actualZeroSlicePrincipalChargeIntegrand data hclean x t := by
            gcongr
            exact huniform t ht
    _ = C * (∫⁻ t in cell,
        actualZeroSlicePrincipalChargeIntegrand data hclean x t ∂ν) := by
      exact lintegral_const_mul' _ _ hC

end

end VPSP.N1GenericFiniteNoiseIntegratedCharge20260925

#print axioms VPSP.N1GenericFiniteNoiseIntegratedCharge20260925.integral_haar_mul_norm_rescaledIntegrand_le_principalCharge
#print axioms VPSP.N1GenericFiniteNoiseIntegratedCharge20260925.lintegral_normalSection_le_factor_mul_principalCharge
#print axioms VPSP.N1GenericFiniteNoiseIntegratedCharge20260925.finiteNoiseCellMass_le_mul_principalCharge
