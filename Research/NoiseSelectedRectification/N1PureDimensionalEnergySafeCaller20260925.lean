import Research.NoiseSelectedRectification.N1EnergySafeRelativeGramImprovement20260925
import Research.NoiseSelectedRectification.N1CanonicalForwardFrozenRelativeGram20260925
import Research.NoiseSelectedRectification.N1StratumDimensionNormalRankConstancy20260925
import Research.NoiseSelectedRectification.P2ActualInverseTangentJacobian
import Research.NoiseSelectedRectification.N1GenericClosedGridDerivativeOscillation20260925

/-! # Pure-dimensional energy-safe finite-noise caller

This is the literal zero-slice caller that combines the two relative Gram
estimates.  Its coefficient is `5^d * exp 2 * 3^r`; it contains neither the
centre derivative norm nor the local Cramer scale.
-/

namespace VPSP.N1PureDimensionalEnergySafeCaller20260925

open MeasureTheory Set Metric
open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2ActualFullRectangleDCT VPSP.P2ActualTangentSliceArea
open VPSP.P2ActualInverseTangentJacobian
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.N1GenericClosedGridDerivativeOscillation20260925
open VPSP.P2LinearProductRescaling VPSP.P2FullRectangleRescaledDCT
open VPSP.N1CertifiedAllocationExactPrincipalProducer20260925
open VPSP.N1GenericFiniteNoiseNormalMultiplierGate20260925
open VPSP.N1EnergySafeRelativeNormalMultiplier20260925
open VPSP.N1EnergySafeRelativeGramImprovement20260925
open VPSP.N1CanonicalForwardFrozenRelativeGram20260925
open VPSP.N1StratumDimensionNormalRankConstancy20260925

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The literal finite-noise integrand is controlled by the principal charge
with a coefficient depending only on the ambient dimension and live rank. -/
theorem haar_mul_norm_rescaledIntegrand_le_pureDimensionalPrincipalCharge
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ)
    (hdim : HasZeroFibreStratumDimensions data stratumDim)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (I : Finset (Fin m)) (hxI : x ∈ normalPivotCell data.forward I)
    {r epsilon : ℝ} (hr : 0 ≤ r) (hepsilon : 0 < epsilon)
    (hgeom : HasEnergySafeStrengthenedInverseRectangleGeometry hclean x r)
    (p : RawCoordinate data x)
    (ht : p.2 ∈ closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd r)
    (hzstratum : actualZeroSlice data hclean x p.2 ∈ data.stratum alpha) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    let z0 := actualZeroSlice data hclean x p.2
    let C := 5 ^ Module.finrank ℝ (NSRSAmbient d) * Real.exp 2
    let D := 3 ^ data.normalRank x
    (linearProductHaarFactor
      (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
      ‖rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
        (actualRawResidual data hclean x)
        (actualRawMultiplier hclean prior x) epsilon p‖ ≤
      C * (D * prior.normalizingConstant *
        (normalGramFactor (actualTangentMap data hclean x (p0.fst, p.2)) *
          (data.gaussianWeight z0 / data.normalGram z0))) *
        Real.exp (-‖p.1‖ ^ 2 / 2) := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let z0 := actualZeroSlice data hclean x p.2
  let C : ℝ := 5 ^ Module.finrank ℝ (NSRSAmbient d) * Real.exp 2
  let D : ℝ := 3 ^ data.normalRank x
  let hold := hasStrengthenedGeometry_of_energySafe hclean x hgeom
  have hrelative : HasActualRelativeNormalMultiplierBound hclean prior x r C := by
    exact hasActualRelativeNormalMultiplierBound_of_energySafeGeometry_relativeGram
      hclean prior I x hr hxI hgeom
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpoint := norm_actual_rescaledIntegrand_le_zeroSliceMultiplier_mul_gaussian
    hclean prior alpha hx hC hepsilon
    (fun q hq => ⟨(hold q hq).1, (hold q hq).2.1.self_of_nhds⟩)
    hrelative p
  let pz : RawCoordinate data x := (p0.fst, p.2)
  have hpz : pz ∈ closedBall p0.fst r ×ˢ closedBall p0.snd r :=
    ⟨mem_closedBall_self hr, ht⟩
  have hgz := hold pz hpz
  have henergy := hgeom pz hpz
  have hzball : z0 ∈
      ball x (closedGridDerivativeStrengthenedUsableRadius data hclean.1 x) := by
    exact mem_ball.mpr ((mem_closedBall.mp henergy.2.2.2).trans_lt
      (energySafeStrengthenedRadius_lt_derivativeRadius data hclean.1 x))
  have hrank : data.normalRank z0 = data.normalRank x :=
    normalRank_eq_of_mem_same_stratum data hclean stratumDim hdim alpha hx hzstratum
  have hgram : data.normalGram z0 ≤ D *
      normalGramFactor (canonicalNormalRestriction
        (fderiv ℝ (derivativeRangeResidual data.forward x) z0)) := by
    have hraw := normalGram_le_three_pow_mul_frozenResidual_canonicalNormalGram
      data hclean.1 I x z0 hxI hzball hrank
    calc
      data.normalGram z0 ≤
          3 ^ data.normalRank z0 *
            normalGramFactor (canonicalNormalRestriction
              (fderiv ℝ (derivativeRangeResidual data.forward x) z0)) := hraw
      _ = D * normalGramFactor (canonicalNormalRestriction
          (fderiv ℝ (derivativeRangeResidual data.forward x) z0)) := by
        rw [hrank]
  have hzero := haarFactor_mul_zeroSliceMultiplier_le_principalCharge_real
    hclean prior alpha p.2 hzstratum hgram hgz.1 hgz.2.1 hgz.2.2.1
  let haar : ℝ := linearProductHaarFactor
    (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _))
  have hhaar : 0 ≤ haar := by
    exact_mod_cast (linearProductHaarFactor_pos
      (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _))).le
  have hgauss : 0 ≤ Real.exp (-‖p.1‖ ^ 2 / 2) := Real.exp_nonneg _
  calc
    haar * ‖rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
        (actualRawResidual data hclean x)
        (actualRawMultiplier hclean prior x) epsilon p‖ ≤
      haar * (C * actualRawMultiplier hclean prior x (p0.fst, p.2) *
        Real.exp (-‖p.1‖ ^ 2 / 2)) := mul_le_mul_of_nonneg_left hpoint hhaar
    _ = C * (haar * actualRawMultiplier hclean prior x (p0.fst, p.2)) *
        Real.exp (-‖p.1‖ ^ 2 / 2) := by ring
    _ ≤ C * (D * prior.normalizingConstant *
        (normalGramFactor (actualTangentMap data hclean x (p0.fst, p.2)) *
          (data.gaussianWeight z0 / data.normalGram z0))) *
        Real.exp (-‖p.1‖ ^ 2 / 2) := by
      gcongr

end
end VPSP.N1PureDimensionalEnergySafeCaller20260925

#print axioms VPSP.N1PureDimensionalEnergySafeCaller20260925.haar_mul_norm_rescaledIntegrand_le_pureDimensionalPrincipalCharge
