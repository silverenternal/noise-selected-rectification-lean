import Research.NoiseSelectedRectification.P2ActualWeightedRectangleDCT
import Research.NoiseSelectedRectification.P2ActualInverseTangentJacobian
import Research.NoiseSelectedRectification.N1GenericActualZeroSliceGqCharge20260925

/-!
# Finite-noise normal multiplier gate for the generic actual inverse

The projected-coordinate inequality already supplies the universal rescaled
normal Gaussian.  The earliest missing factor is therefore not another
kernel envelope, but relative control of the live inverse-chart multiplier
by its zero-normal value on the same tangent slice.
-/

namespace VPSP.N1GenericFiniteNoiseNormalMultiplierGate20260925

open MeasureTheory Set Metric
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSInverseCellProjectedGaussian
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2ActualFullRectangleDCT VPSP.P2FullRectangleRescaledDCT
open VPSP.P2ActualInverseTangentJacobian VPSP.P2ActualTangentSliceArea
open VPSP.P2LinearProductRescaling VPSP.P1RectangularNormalGram
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.N1GenericActualZeroSliceGqCharge20260925

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The exact off-zero factor missing from the current closed-grid API.
Unlike the absolute compact supremum used by local DCT, this compares the
live determinant/prior multiplier to the zero-normal multiplier at the same
tangent coordinate. -/
def HasActualRelativeNormalMultiplierBound
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (x : NSRSAmbient d) (r C : ℝ) : Prop :=
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  ∀ p : RawCoordinate data x,
    p ∈ closedBall p0.fst r ×ˢ closedBall p0.snd r →
      ‖actualRawMultiplier hclean prior x p‖ ≤
        C * actualRawMultiplier hclean prior x (p0.fst, p.2)

/-- The actual raw multiplier is nonnegative everywhere. -/
theorem actualRawMultiplier_nonneg
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (x : NSRSAmbient d) (p : RawCoordinate data x) :
    0 ≤ actualRawMultiplier hclean prior x p := by
  unfold actualRawMultiplier
  exact mul_nonneg (abs_nonneg _) (prior.density_nonneg _)

/-- The exact factorwise bridge from the zero-normal multiplier to the
registered zero-slice principal charge.  Its only extra geometric input is
the forward-versus-frozen-residual Gram comparison in the direction forced
by the two denominators. -/
theorem haarFactor_mul_zeroSliceMultiplier_le_principalCharge_real
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d}
    (t : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    {D : ℝ}
    (hz : actualZeroSlice data hclean x t ∈ data.stratum alpha)
    (hgram : data.normalGram (actualZeroSlice data hclean x t) ≤
      D * normalGramFactor (canonicalNormalRestriction
        (fderiv ℝ (derivativeRangeResidual data.forward x)
          (actualZeroSlice data hclean x t))))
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
    (linearProductHaarFactor
      (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
        actualRawMultiplier hclean prior x (p0.fst, t) ≤
      D * prior.normalizingConstant *
        (normalGramFactor (actualTangentMap data hclean x (p0.fst, t)) *
          (data.gaussianWeight (actualZeroSlice data hclean x t) /
            data.normalGram (actualZeroSlice data hclean x t))) := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let p : RawCoordinate data x := (p0.fst, t)
  let z := actualZeroSlice data hclean x t
  let Jr := normalGramFactor (canonicalNormalRestriction
    (fderiv ℝ (derivativeRangeResidual data.forward x) z))
  let Jf := data.normalGram z
  let Jt := normalGramFactor (actualTangentMap data hclean x p)
  have heq := haarFactor_mul_actualRawMultiplier_eq_tangent_density
    data hclean x prior p hq hlocal hc1
  have heq' :
      (linearProductHaarFactor
        ((euclideanRankSelectedProductDerivativeEquiv data.forward
          (hclean.1.of_le (by norm_num)) x).trans
          (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
          actualRawMultiplier hclean prior x p =
        (Jt / Jr) * (prior.normalizingConstant * data.gaussianWeight z) := by
    simpa [p, p0, z, Jr, Jt, actualZeroSlice] using heq
  have hJr : 0 < Jr := by
    exact normalGramFactor_pos_of_injective _ (canonicalNormalRestriction_injective _)
  have hJf : 0 < Jf := by
    exact VPSP.P2NSRSNormalGramBase.normalGram_pos_on_stratum data alpha hz
  have hJt : 0 ≤ Jt := normalGramFactor_nonneg _
  have hw : 0 ≤ data.gaussianWeight z := by
    exact (Real.exp_pos _).le
  have hA : 0 ≤ prior.normalizingConstant * Jt * data.gaussianWeight z :=
    mul_nonneg (mul_nonneg prior.normalizingConstant_pos.le hJt) hw
  have hscaled := mul_le_mul_of_nonneg_left hgram hA
  dsimp only [p0, p, z, Jr, Jf, Jt] at heq' hJr hJf hscaled ⊢
  rw [heq']
  field_simp [hJr.ne', hJf.ne']
  nlinarith

/-- A relative multiplier comparison and the already-proved projected
residual inequality give the complete finite-noise normal-section bound by
the universal standard Gaussian.  The estimate is pointwise in the tangent
coordinate and uniform in every positive noise level for which the rescaled
point remains in the same product cell. -/
theorem norm_actual_rescaledIntegrand_le_zeroSliceMultiplier_mul_gaussian
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    {r C epsilon : ℝ} (hC : 0 ≤ C)
    (hepsilon : 0 < epsilon)
    (hgeom : ∀ p : RawCoordinate data x,
      p ∈ closedBall
          (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) x x).fst r ×ˢ
        closedBall
          (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) x x).snd r →
      WithLp.toLp 2 p ∈ (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).target ∧
      euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x (WithLp.toLp 2 p) =
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm (WithLp.toLp 2 p))
    (hrelative : HasActualRelativeNormalMultiplierBound hclean prior x r C)
    (p : RawCoordinate data x) :
    ‖rescaledRectangleIntegrand
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).fst r
      (closedBall
        (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).snd r)
      (actualRawResidual data hclean x)
      (actualRawMultiplier hclean prior x) epsilon p‖ ≤
      C * actualRawMultiplier hclean prior x
        ((euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).fst, p.2) *
        Real.exp (-‖p.1‖ ^ 2 / 2) := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let P := normalAffine p0.fst epsilon p
  by_cases hp : p ∈ rescaledRectangle p0.fst r (closedBall p0.snd r) epsilon
  · have hP : P ∈ closedBall p0.fst r ×ˢ closedBall p0.snd r := hp
    have hg := hgeom P hP
    have hkernel := residualGaussianLikelihood_le_projectedGaussian
      data hclean x (WithLp.toLp 2 P) hg.1 hg.2 hepsilon
    have hfst : p0.fst =
        derivativeRangeProjection (fderiv ℝ data.forward x) data.target := by
      change derivativeRangeProjection (fderiv ℝ data.forward x) (data.forward x) = _
      rw [forward_eq_target_of_mem_stratum data alpha hx]
    have hprojected :
        Real.exp (-‖P.1 - derivativeRangeProjection
          (fderiv ℝ data.forward x) data.target‖ ^ 2 / (2 * epsilon ^ 2)) =
          Real.exp (-‖p.1‖ ^ 2 / 2) := by
      dsimp [P, normalAffine]
      rw [hfst]
      have heps : epsilon ≠ 0 := hepsilon.ne'
      congr 1
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hepsilon]
      field_simp [heps]
    have hlike : Real.exp
        (-‖actualRawResidual data hclean x P‖ ^ 2 / (2 * epsilon ^ 2)) ≤
          Real.exp (-‖p.1‖ ^ 2 / 2) := by
      have hprojected' : Real.exp
          (-‖(WithLp.toLp 2 P).fst - derivativeRangeProjection
            (fderiv ℝ data.forward x) data.target‖ ^ 2 / (2 * epsilon ^ 2)) =
            Real.exp (-‖p.1‖ ^ 2 / 2) := by
        simpa only [WithLp.toLp_fst] using hprojected
      rw [hprojected'] at hkernel
      simpa only [residualGaussianLikelihood, actualRawResidual] using hkernel
    rw [rescaledRectangleIntegrand, indicator_of_mem hp, norm_mul,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul (hrelative P hP) hlike (Real.exp_nonneg _)
      (mul_nonneg hC (actualRawMultiplier_nonneg hclean prior x _))
  · rw [rescaledRectangleIntegrand, indicator_of_notMem hp, norm_zero]
    exact mul_nonneg
      (mul_nonneg hC
        (actualRawMultiplier_nonneg hclean prior x _))
      (Real.exp_nonneg _)

end

end VPSP.N1GenericFiniteNoiseNormalMultiplierGate20260925

#print axioms VPSP.N1GenericFiniteNoiseNormalMultiplierGate20260925.norm_actual_rescaledIntegrand_le_zeroSliceMultiplier_mul_gaussian
#print axioms VPSP.N1GenericFiniteNoiseNormalMultiplierGate20260925.haarFactor_mul_zeroSliceMultiplier_le_principalCharge_real
