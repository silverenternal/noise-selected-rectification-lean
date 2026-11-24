import Research.NoiseSelectedRectification.N1GenericNormalGramQuantitativeComparison20260925
import Research.NoiseSelectedRectification.N1GenericFiniteNoiseNormalMultiplierGate20260925

/-!
# Closed forward/frozen Gram caller for the finite-noise gate

The derivative-oscillation and determinant middleware are applied at the
literal zero-slice point and fed directly to the existing principal-charge
gate.  Thus the forward/frozen Gram hypothesis is no longer a free caller
assumption whenever that point lies in the strengthened closed-grid ball.
-/

namespace VPSP.N1GenericFiniteNoiseGramCaller20260925

open MeasureTheory Set Metric
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1RectangularNormalGram
open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSPivotNormalScale
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2ActualFullRectangleDCT VPSP.P2FullRectangleRescaledDCT
open VPSP.P2ActualInverseTangentJacobian VPSP.P2ActualTangentSliceArea
open VPSP.P2LinearProductRescaling
open VPSP.N1GenericActualZeroSliceGqCharge20260925
open VPSP.N1GenericClosedGridDerivativeOscillation20260925
open VPSP.N1GenericNormalGramQuantitativeComparison20260925
open VPSP.N1GenericFiniteNoiseNormalMultiplierGate20260925

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- Direct finite-noise principal-charge caller with the former Gram
comparison hypothesis discharged by the derived quantitative modulus. -/
theorem haarFactor_mul_zeroSliceMultiplier_le_principalCharge_of_strengthenedRadius
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d}
    (I : Finset (Fin m)) (hxI : x ∈ normalPivotCell data.forward I)
    (t : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (hzball : actualZeroSlice data hclean x t ∈
      ball x (closedGridDerivativeStrengthenedUsableRadius data hclean.1 x))
    (hz : actualZeroSlice data hclean x t ∈ data.stratum alpha)
    (hq : WithLp.toLp 2
      ((euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).fst, t) ∈
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).target)
    (hlocal : euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x =ᶠ[nhds (WithLp.toLp 2
        ((euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).fst, t))]
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).symm)
    (hc1 : ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x)
      (WithLp.toLp 2 ((euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).fst, t))) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    let z := actualZeroSlice data hclean x t
    let F := fderiv ℝ data.forward z
    let c := gluedPivotDerivativeCramerScale data.forward x / 2
    let U := ‖canonicalNormalRestriction F‖ ^
      Module.finrank ℝ (canonicalNormalSpace F)
    let D := U / c ^ Module.finrank ℝ (submersionNormalSpace data.forward x)
    (linearProductHaarFactor
      (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
        actualRawMultiplier hclean prior x (p0.fst, t) ≤
      D * prior.normalizingConstant *
        (normalGramFactor (actualTangentMap data hclean x (p0.fst, t)) *
          (data.gaussianWeight z / data.normalGram z)) := by
  dsimp only
  apply haarFactor_mul_zeroSliceMultiplier_le_principalCharge_real
    hclean prior alpha t hz
  · exact normalGram_le_explicit_mul_frozenResidual_canonicalNormalGram
      data hclean.1 I x (actualZeroSlice data hclean x t) hxI hzball
  · exact hq
  · exact hlocal
  · exact hc1

end

end VPSP.N1GenericFiniteNoiseGramCaller20260925

#print axioms VPSP.N1GenericFiniteNoiseGramCaller20260925.haarFactor_mul_zeroSliceMultiplier_le_principalCharge_of_strengthenedRadius
