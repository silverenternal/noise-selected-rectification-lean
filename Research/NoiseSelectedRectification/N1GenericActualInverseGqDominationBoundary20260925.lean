import Research.NoiseSelectedRectification.P2ActualInverseTangentJacobian
import Research.NoiseSelectedRectification.G2_2LocalIntrinsicGqDensityFloor20260923
import Research.NoiseSelectedRectification.MathlibBridgesLaplaceTools

/-!
# Generic actual-inverse to intrinsic-`G_q` domination boundary

The strict Euclidean inverse has an exact live Jacobian factorisation, while
the promoted `G_q` field controls the Gaussian-over-normal-Gram coefficient
on the zero fibre.  The missing generic N1 step is a same-cell distortion
comparison between those two quantities.  This file isolates that comparison
as the only extra premise of the pointwise transfer and records that
integrability of `G_q` alone cannot control an arbitrary live multiplier.

No affine chart, epsilon-dependent allocation, or independent summable
envelope is used here.
-/

namespace VPSP.N1GenericActualInverseGqDominationBoundary20260925

open Filter Topology MeasureTheory Set
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2ActualInverseTangentJacobian
open VPSP.P2ActualFullRectangleDCT
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2LinearProductRescaling VPSP.P2LinearProductHaarNormDet
open VPSP.P2NSRSNormalGramBase
open VPSP.P2NSRSClosedGridTaylor
open VPSP.G2_2LocalIntrinsicGqDensityFloor20260923

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The literal zero-normal retraction of a raw inverse coordinate.  Existing
owned-cell theorems identify this point with the same literal stratum as the
cell; keeping it explicit prevents charging every tangent point to one chart
anchor. -/
def actualInverseZeroSlicePoint
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) (p : RawCoordinate data x) : NSRSAmbient d :=
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  Xi (WithLp.toLp 2 (p0.fst, p.snd))

/-- The exact missing same-cell comparison.  Its left side is the live
tangent-over-frozen-residual density furnished by the actual inverse
differential.  Its right side is the principal coefficient at the literal
zero-fibre anchor, multiplied by one cell-independent distortion constant.

This is deliberately a proposition rather than a field of the fibre
skeleton: it is the estimate that a quantitative inverse/area argument must
derive from the closed-grid radius, Cramer scale and Taylor remainder. -/
def HasActualInverseSameCellDistortion
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) (p : RawCoordinate data x) (C : ℝ) : Prop :=
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let B := fderiv ℝ (derivativeRangeResidual data.forward x)
    (Xi (WithLp.toLp 2 p))
  let s := actualInverseZeroSlicePoint data hclean x p
  normalGramFactor (actualTangentMap data hclean x p) /
      normalGramFactor (canonicalNormalRestriction B) *
        data.gaussianWeight (Xi (WithLp.toLp 2 p)) ≤
    C * (data.gaussianWeight s / data.normalGram s)

/-- Once the missing same-cell comparison is supplied, the exact actual
inverse Jacobian coefficient is dominated by the *same* promoted intrinsic
`G_q` value at the anchor.  The proof uses the live inverse differential
factorisation and the existing principal-term floor; it introduces no second
envelope. -/
theorem actualInverseJacobian_mul_gaussianWeight_le_closedGridGq
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : NSRSAmbient d)
    (p : RawCoordinate data x)
    (hslice : actualInverseZeroSlicePoint data hclean x p ∈ data.stratum alpha)
    (hq : WithLp.toLp 2 p ∈ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hlocal : euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x =ᶠ[nhds (WithLp.toLp 2 p)]
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm)
    (hc1 : ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) (WithLp.toLp 2 p))
    {C : ℝ} (hC : 0 ≤ C)
    (hdist : HasActualInverseSameCellDistortion data hclean x p C) :
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x
    normalGramFactor (fderiv ℝ Xi (WithLp.toLp 2 p)) *
        data.gaussianWeight (Xi (WithLp.toLp 2 p)) ≤
      C * closedGridDerivedIntrinsicGqIntegrand q data hclean.1
        (actualInverseZeroSlicePoint data hclean x p) := by
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  have hfactor := actualInverse_normalGram_eq_tangent_over_residual
    data hclean x p hq hlocal hc1
  have hprincipal :=
    gaussian_div_normalGram_le_closedGridDerivedIntrinsicGqIntegrand
      q data hclean.1 (actualInverseZeroSlicePoint data hclean x p)
        (normalGram_pos_on_stratum data alpha hslice)
  dsimp only [Xi]
  rw [hfactor]
  exact hdist.trans (mul_le_mul_of_nonneg_left hprincipal hC)

/-- COV-facing form of the same transfer.  The fixed linear-product Haar
factor converts the actual ambient determinant in `actualRawMultiplier` to
the metric inverse Jacobian.  Thus the one missing distortion comparison is
also sufficient for the literal inverse-chart density used by the square COV
pipeline. -/
theorem haarFactor_mul_actualRawMultiplier_le_closedGridGq
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) (x : NSRSAmbient d)
    (p : RawCoordinate data x)
    (hslice : actualInverseZeroSlicePoint data hclean x p ∈ data.stratum alpha)
    (hq : WithLp.toLp 2 p ∈ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hlocal : euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x =ᶠ[nhds (WithLp.toLp 2 p)]
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm)
    (hc1 : ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) (WithLp.toLp 2 p))
    {C : ℝ} (hC : 0 ≤ C)
    (hdist : HasActualInverseSameCellDistortion data hclean x p C) :
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    (linearProductHaarFactor
        (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
        actualRawMultiplier hclean prior x p ≤
      prior.normalizingConstant * C *
        closedGridDerivedIntrinsicGqIntegrand q data hclean.1
          (actualInverseZeroSlicePoint data hclean x p) := by
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let B := fderiv ℝ (derivativeRangeResidual data.forward x)
    (Xi (WithLp.toLp 2 p))
  let ratio := normalGramFactor (actualTangentMap data hclean x p) /
    normalGramFactor (canonicalNormalRestriction B)
  have heq := haarFactor_mul_actualRawMultiplier_eq_tangent_density
    data hclean x prior p hq hlocal hc1
  have hprincipal :=
    gaussian_div_normalGram_le_closedGridDerivedIntrinsicGqIntegrand
      q data hclean.1 (actualInverseZeroSlicePoint data hclean x p)
        (normalGram_pos_on_stratum data alpha hslice)
  have hdist' : ratio * data.gaussianWeight (Xi (WithLp.toLp 2 p)) ≤
      C * (data.gaussianWeight (actualInverseZeroSlicePoint data hclean x p) /
        data.normalGram (actualInverseZeroSlicePoint data hclean x p)) := by
    exact hdist
  have hstep := mul_le_mul_of_nonneg_left hdist' prior.normalizingConstant_pos.le
  have hfloor := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hprincipal hC) prior.normalizingConstant_pos.le
  calc
    _ = prior.normalizingConstant *
        (ratio * data.gaussianWeight (Xi (WithLp.toLp 2 p))) := by
      rw [heq]
      ring
    _ ≤ prior.normalizingConstant *
        (C * (data.gaussianWeight (actualInverseZeroSlicePoint data hclean x p) /
          data.normalGram (actualInverseZeroSlicePoint data hclean x p))) := hstep
    _ ≤ prior.normalizingConstant *
        (C * closedGridDerivedIntrinsicGqIntegrand q data hclean.1
          (actualInverseZeroSlicePoint data hclean x p)) := hfloor
    _ = _ := by ring

/-- Measure-theoretic endpoint of a same-cell pointwise comparison.  This
abstract form makes the remaining obligation precise: measurability of the
live coefficient plus domination by the one `G_q` field is sufficient for
integrability on the unchanged cell. -/
theorem integrableOn_of_le_same_closedGridGq
    {X : Type*} [MeasurableSpace X]
    {mu : Measure X} {cell : Set X}
    {live gq : X → ℝ} {C : ℝ}
    (hcell : MeasurableSet cell)
    (hlive : AEStronglyMeasurable live (mu.restrict cell))
    (hgq : IntegrableOn gq cell mu)
    (hdom : ∀ x ∈ cell, ‖live x‖ ≤ C * gq x) :
    IntegrableOn live cell mu := by
  have hmajor : IntegrableOn (fun x => C * gq x) cell mu := hgq.const_mul C
  apply hmajor.mono' hlive
  apply ae_restrict_of_forall_mem hcell
  intro x hx
  simpa only [Real.norm_eq_abs] using hdom x hx

/-- Scalar obstruction: an integrable Gaussian field does not make a live
multiplier integrable unless a domination comparison is proved.  Here the
multiplier cancels the entire Gaussian decay and leaves the nonintegrable
constant density.  This is a logical counterexample to deriving the preceding
same-cell premise from `G_q` integrability alone; it is not presented as an
NSR-S inverse chart. -/
theorem gaussian_integrable_but_cancelled_live_multiplier_not_integrable :
    Integrable (fun x : ℝ => Real.exp (-(x ^ 2))) volume ∧
      ¬ Integrable (fun x : ℝ =>
        Real.exp (x ^ 2) * Real.exp (-(x ^ 2))) volume := by
  constructor
  · simpa using (integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one)
  · intro h
    have hone : Integrable (fun _ : ℝ => (1 : ℝ)) volume := by
      convert h using 1
      funext x
      rw [← Real.exp_add]
      simp
    rcases integrable_const_iff.mp hone with hzero | hfinite
    · norm_num at hzero
    · have hlt := hfinite.measure_univ_lt_top
      rw [Real.volume_univ] at hlt
      exact (lt_irrefl (⊤ : ENNReal)) hlt

end

end VPSP.N1GenericActualInverseGqDominationBoundary20260925

#print axioms VPSP.N1GenericActualInverseGqDominationBoundary20260925.actualInverseJacobian_mul_gaussianWeight_le_closedGridGq
#print axioms VPSP.N1GenericActualInverseGqDominationBoundary20260925.haarFactor_mul_actualRawMultiplier_le_closedGridGq
#print axioms VPSP.N1GenericActualInverseGqDominationBoundary20260925.integrableOn_of_le_same_closedGridGq
#print axioms VPSP.N1GenericActualInverseGqDominationBoundary20260925.gaussian_integrable_but_cancelled_live_multiplier_not_integrable
