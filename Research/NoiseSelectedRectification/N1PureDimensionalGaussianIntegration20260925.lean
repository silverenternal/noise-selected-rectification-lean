import Research.NoiseSelectedRectification.N1PureDimensionalEnergySafeCaller20260925
import Research.NoiseSelectedRectification.P2LinearNormalGaussianMass
import Research.NoiseSelectedRectification.N1CertifiedAllocationExactPrincipalProducer20260925

/-! # Pure-dimensional Gaussian integration middleware

This file isolates the exact measure-theoretic step after the new
M-free pointwise caller.  It contains no old `M / sigma` envelope and makes
the measurability and Gaussian-majorant obligations explicit.
-/
namespace VPSP.N1PureDimensionalGaussianIntegration20260925

open MeasureTheory Set
open scoped ENNReal
open VPSP.P2LinearNormalGaussianMass

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem lintegral_ofReal_le_pureGaussian_majorant
    (A : ℝ) (f : E → ℝ)
    (hA : 0 ≤ A)
    (hpoint : ∀ u, ENNReal.ofReal (f u) ≤
      ENNReal.ofReal (A * Real.exp (-‖u‖ ^ 2 / 2))) :
    (∫⁻ u, ENNReal.ofReal (f u)) ≤
      ENNReal.ofReal A * ENNReal.ofReal
        ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2)) := by
  let g : E → ℝ := fun u => Real.exp (-‖u‖ ^ 2 / 2)
  have hg : Integrable g volume := by
    simpa [g] using
      (integrable_gaussian_injective
        (ContinuousLinearMap.id ℝ E) Function.injective_id)
  have hpoint' : ∀ᵐ u ∂volume,
      ENNReal.ofReal (f u) ≤ ENNReal.ofReal (A * g u) := by
    filter_upwards [] with u
    simpa [g] using hpoint u
  calc
    (∫⁻ u, ENNReal.ofReal (f u)) ≤
        ∫⁻ u, ENNReal.ofReal (A * g u) :=
      lintegral_mono_ae hpoint'
    _ = ENNReal.ofReal A *
        ENNReal.ofReal ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · rw [integral_const_mul]
        · rw [integral_standardGaussian]
          rw [ENNReal.ofReal_mul hA]
      · exact hg.const_mul A
      · exact ae_of_all _ (fun u => by positivity)
  
end
end VPSP.N1PureDimensionalGaussianIntegration20260925

#print axioms VPSP.N1PureDimensionalGaussianIntegration20260925.lintegral_ofReal_le_pureGaussian_majorant

namespace VPSP.N1PureDimensionalGaussianIntegration20260925

open MeasureTheory Set Metric
open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2ActualFullRectangleDCT VPSP.P2ActualTangentSliceArea
open VPSP.P2LinearProductRescaling VPSP.P2FullRectangleRescaledDCT
open VPSP.P2ActualInverseTangentJacobian
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.N1EnergySafeRelativeNormalMultiplier20260925
open VPSP.N1PureDimensionalEnergySafeCaller20260925
open VPSP.N1CertifiedAllocationExactPrincipalProducer20260925

variable {d m : ℕ} {ι : Type*} [Countable ι]

theorem lintegral_literal_normalSection_le_purePrincipal
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ)
    (hdim : HasZeroFibreStratumDimensions data stratumDim)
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
    let z0 := actualZeroSlice data hclean x t
    let C : ℝ := 5 ^ Module.finrank ℝ (NSRSAmbient d) * Real.exp 2
    let D : ℝ := 3 ^ data.normalRank x
    let J := normalGramFactor (actualTangentMap data hclean x (p0.fst, t))
    let W := data.gaussianWeight z0 / data.normalGram z0
    let A : ℝ := C * (D * prior.normalizingConstant * (J * W))
    (∫⁻ u : (fderiv ℝ data.forward x).toLinearMap.range,
      ENNReal.ofReal
        ((linearProductHaarFactor
          (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
          ‖rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
            (actualRawResidual data hclean x)
            (actualRawMultiplier hclean prior x) epsilon (u, t)‖)) ≤
      ENNReal.ofReal A * ENNReal.ofReal
        ((2 * Real.pi) ^
          ((Module.finrank ℝ (fderiv ℝ data.forward x).toLinearMap.range : ℝ) / 2)) := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let z0 := actualZeroSlice data hclean x t
  let C : ℝ := 5 ^ Module.finrank ℝ (NSRSAmbient d) * Real.exp 2
  let D : ℝ := 3 ^ data.normalRank x
  let J := normalGramFactor (actualTangentMap data hclean x (p0.fst, t))
  let W := data.gaussianWeight z0 / data.normalGram z0
  let A : ℝ := C * (D * prior.normalizingConstant * (J * W))
  have hnormal : 0 < data.normalGram z0 :=
    VPSP.P2NSRSNormalGramBase.normalGram_pos_on_stratum data alpha hzstratum
  have hA : 0 ≤ A := by
    dsimp [A, C, D, J, W]
    have hC : 0 ≤ (5 : ℝ) ^ Module.finrank ℝ (NSRSAmbient d) * Real.exp 2 :=
      mul_nonneg (pow_nonneg (by norm_num) _) (Real.exp_nonneg _)
    have hD : 0 ≤ (3 : ℝ) ^ data.normalRank x := pow_nonneg (by norm_num) _
    have hJ : 0 ≤ normalGramFactor (actualTangentMap data hclean x (p0.fst, t)) :=
      normalGramFactor_nonneg _
    have hW : 0 ≤ data.gaussianWeight z0 / data.normalGram z0 :=
      div_nonneg (Real.exp_pos _).le hnormal.le
    exact mul_nonneg hC
      (mul_nonneg (mul_nonneg hD prior.normalizingConstant_pos.le)
        (mul_nonneg hJ hW))
  apply lintegral_ofReal_le_pureGaussian_majorant A
    (fun u => (linearProductHaarFactor
      (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
      ‖rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
        (actualRawResidual data hclean x)
        (actualRawMultiplier hclean prior x) epsilon (u, t)‖) hA
  intro u
  apply ENNReal.ofReal_le_ofReal
  have hp := haar_mul_norm_rescaledIntegrand_le_pureDimensionalPrincipalCharge
    hclean prior stratumDim hdim alpha hx I hxI hr hepsilon hgeom (u, t) ht hzstratum
  simpa [A, C, D, J, W, p0, e, z0] using hp

end VPSP.N1PureDimensionalGaussianIntegration20260925

#print axioms VPSP.N1PureDimensionalGaussianIntegration20260925.lintegral_literal_normalSection_le_purePrincipal
