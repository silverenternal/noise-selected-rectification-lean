import Research.NoiseSelectedRectification.N1EnergySafeRelativeNormalMultiplier20260925
import Research.NoiseSelectedRectification.P2LinearNormalGaussianMass
import Research.NoiseSelectedRectification.N1CertifiedAllocationExactPrincipalProducer20260925
import Research.NoiseSelectedRectification.N1GenericFiniteNoiseIntegratedCharge20260925

/-! # Energy-safe integrated finite-noise charge -/
namespace VPSP.N1EnergySafeIntegratedFiniteNoiseCharge20260925
set_option maxHeartbeats 3000000
open scoped ENNReal
open MeasureTheory Set Metric
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P1RectangularNormalGram VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSPivotNormalScale VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility VPSP.P2LinearProductRescaling
open VPSP.P2FullRectangleRescaledDCT VPSP.P2ActualFullRectangleDCT
open VPSP.P2ActualInverseTangentJacobian VPSP.P2ActualTangentSliceArea
open VPSP.P2LinearNormalGaussianMass
open VPSP.N1GenericClosedGridDerivativeOscillation20260925
open VPSP.N1EnergySafeRelativeNormalMultiplier20260925
open VPSP.N1GenericActualZeroSliceGqCharge20260925
open VPSP.N1GenericFiniteNoiseIntegratedCharge20260925
noncomputable section
variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The centre/tangent dependent factor left after exact integration of the
standard normal Gaussian.  Keeping it explicit exposes the sole uniformity
obligation needed by the countable allocation consumer. -/
def energySafeIntegratedFiniteNoiseFactor
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (x : NSRSAmbient d)
    (t : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) : ℝ≥0∞ :=
  let z0 := actualZeroSlice data hclean x t
  let sigma := gluedPivotDerivativeCramerScale data.forward x
  let M := ‖fderiv ℝ data.forward x‖ + sigma / 2 + 1
  let Crel := (M / (sigma / 4)) ^ Module.finrank ℝ (NSRSAmbient d) *
    Real.exp 2
  let F := fderiv ℝ data.forward z0
  let c := sigma / 2
  let U := ‖canonicalNormalRestriction F‖ ^ Module.finrank ℝ (canonicalNormalSpace F)
  let D := U / c ^ Module.finrank ℝ (submersionNormalSpace data.forward x)
  ENNReal.ofReal (Crel * D * prior.normalizingConstant) *
    ENNReal.ofReal ((2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2))

/-- ENNReal form of the fixed-tangent normal integration theorem, aligned
exactly with `actualZeroSlicePrincipalChargeIntegrand`. -/
theorem lintegral_normalSection_le_energySafeFactor_mul_principalCharge
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (I : Finset (Fin m)) (hxI : x ∈ normalPivotCell data.forward I)
    {r epsilon : ℝ} (hr : 0 ≤ r) (hepsilon : 0 < epsilon)
    (hgeom : HasEnergySafeStrengthenedInverseRectangleGeometry hclean x r)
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
      energySafeIntegratedFiniteNoiseFactor hclean prior x t *
        actualZeroSlicePrincipalChargeIntegrand data hclean x t := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let z0 := actualZeroSlice data hclean x t
  let sigma := gluedPivotDerivativeCramerScale data.forward x
  let M := ‖fderiv ℝ data.forward x‖ + sigma / 2 + 1
  let Crel := (M / (sigma / 4)) ^ Module.finrank ℝ (NSRSAmbient d) *
    Real.exp 2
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
      haar_mul_norm_rescaledIntegrand_le_energySafePrincipalCharge
        hclean prior alpha hx I hxI hr hepsilon hgeom (u, t) ht hzstratum
    change _ ≤ A * (J * W) * Real.exp (-‖u‖ ^ 2 / 2)
    convert h using 1 <;> dsimp [A, J, W, Crel, D, U, c, M, sigma, F, z0, p0, e] <;> ring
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
    _ = energySafeIntegratedFiniteNoiseFactor hclean prior x t *
        actualZeroSlicePrincipalChargeIntegrand data hclean x t := by
      change ENNReal.ofReal A * (ENNReal.ofReal J * ENNReal.ofReal W) *
        ENNReal.ofReal G =
          (ENNReal.ofReal A * ENNReal.ofReal G) *
            (ENNReal.ofReal J * ENNReal.ofReal W)
      ac_rfl

/-- Exact tangent-cell integration middleware.  A finite uniform bound for
the explicit local factor turns the fixed-tangent theorem into the precise
principal-charge inequality consumed by the certified allocation API. -/
theorem finiteNoiseCellMass_le_mul_energySafePrincipalCharge
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ) (alpha : ι) {x : NSRSAmbient d}
    (hx : x ∈ data.stratum alpha)
    (I : Finset (Fin m)) (hxI : x ∈ normalPivotCell data.forward I)
    {r epsilon : ℝ} (hr : 0 ≤ r) (hepsilon : 0 < epsilon)
    (hgeom : HasEnergySafeStrengthenedInverseRectangleGeometry hclean x r)
    (cell : Set
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (hcell : MeasurableSet cell)
    (hcellsub : cell ⊆ closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd r)
    (howned : ∀ t ∈ cell,
      actualZeroSlice data hclean x t ∈ data.stratum alpha)
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (huniform : ∀ t ∈ cell, energySafeIntegratedFiniteNoiseFactor hclean prior x t ≤ C) :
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
              energySafeIntegratedFiniteNoiseFactor hclean prior x t *
                actualZeroSlicePrincipalChargeIntegrand data hclean x t :=
            lintegral_normalSection_le_energySafeFactor_mul_principalCharge
              hclean prior alpha hx I hxI hr hepsilon hgeom t
                (hcellsub ht) (howned t ht)
          _ ≤ C * actualZeroSlicePrincipalChargeIntegrand data hclean x t := by
            gcongr
            exact huniform t ht
    _ = C * (∫⁻ t in cell,
        actualZeroSlicePrincipalChargeIntegrand data hclean x t ∂ν) := by
      exact lintegral_const_mul' _ _ hC

end
end VPSP.N1EnergySafeIntegratedFiniteNoiseCharge20260925

#print axioms VPSP.N1EnergySafeIntegratedFiniteNoiseCharge20260925.lintegral_normalSection_le_energySafeFactor_mul_principalCharge
#print axioms VPSP.N1EnergySafeIntegratedFiniteNoiseCharge20260925.finiteNoiseCellMass_le_mul_energySafePrincipalCharge
