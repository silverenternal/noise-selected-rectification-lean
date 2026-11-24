import Research.NoiseSelectedRectification.P2ActualFullRectangleDCT
import Research.NoiseSelectedRectification.P2NSRSEuclideanInverseDifferential
import Research.NoiseSelectedRectification.P2NSRSForwardResidualNormalCancellation

namespace VPSP.P2ActualResidualNormalGram

open Filter Topology Metric
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1RectangularNormalGram
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1CleanStratumLocalRecognition VPSP.P1RankSelectedInverseTubeDifferential
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSEuclideanInverseDifferential
open VPSP.P2NSRSEuclideanInverseRegularity VPSP.P2NSRSFrozenSliceKernel
open VPSP.P2NSRSFrozenGramProjection VPSP.P2NSRSForwardResidualNormalCancellation
open VPSP.P2ActualFullRectangleDCT

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]
  (data : NSRSFibreSkeleton d m ι) (hclean : HasCleanStratumCompatibility data)
  (x : NSRSAmbient d)

/-- The literal normal block occurring in the full rectangle Gaussian limit. -/
def actualNormalMap (p : RawCoordinate data x) :
    (fderiv ℝ data.forward x).toLinearMap.range →L[ℝ] NSRSAmbient m :=
  (fderiv ℝ (actualRawResidual data hclean x) p).comp (ContinuousLinearMap.inl ℝ _ _)

theorem actualNormalMap_eq_forward_comp_inverseNormal
    (p : RawCoordinate data x)
    (hc1 : ContDiffAt ℝ 1 (euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x) (WithLp.toLp 2 p)) :
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x
    actualNormalMap data hclean x p =
      (fderiv ℝ data.forward (Xi (WithLp.toLp 2 p))).comp
        ((fderiv ℝ Xi (WithLp.toLp 2 p)).comp (euclideanProductInl _ _)) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let eLp := WithLp.prodContinuousLinearEquiv 2 ℝ
    (fderiv ℝ data.forward x).toLinearMap.range
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
  have hXi : HasFDerivAt (fun q : RawCoordinate data x => Xi (WithLp.toLp 2 q))
      ((fderiv ℝ Xi (WithLp.toLp 2 p)).comp eLp.symm.toContinuousLinearMap) p :=
    hc1.differentiableAt_one.hasFDerivAt.comp p eLp.symm.hasFDerivAt
  have hF := (hf.differentiable one_ne_zero (Xi (WithLp.toLp 2 p))).hasFDerivAt
  have hR := (hF.comp p hXi).sub_const data.target
  have hderiv : fderiv ℝ (actualRawResidual data hclean x) p =
      (fderiv ℝ data.forward (Xi (WithLp.toLp 2 p))).comp
        ((fderiv ℝ Xi (WithLp.toLp 2 p)).comp eLp.symm.toContinuousLinearMap) :=
    hR.fderiv
  unfold actualNormalMap
  rw [hderiv]
  rfl

/-- Kernel equality removes the actual inverse derivative's tangent shear
before taking the rectangular Gaussian volume. -/
theorem actualNormalMap_eq_forward_comp_frozenNormal
    (p : RawCoordinate data x)
    (hc1 : ContDiffAt ℝ 1 (euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x) (WithLp.toLp 2 p))
    (hker :
      (fderiv ℝ (derivativeRangeResidual data.forward x)
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x (WithLp.toLp 2 p))).toLinearMap.ker =
      (fderiv ℝ data.forward
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x (WithLp.toLp 2 p))).toLinearMap.ker)
    (hright :
      (fderiv ℝ (derivativeRangeResidual data.forward x)
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x (WithLp.toLp 2 p))).comp
      ((fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) (WithLp.toLp 2 p)).comp
        (euclideanProductInl _ _)) = ContinuousLinearMap.id ℝ _) :
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x
    let z := Xi (WithLp.toLp 2 p)
    let B := fderiv ℝ (derivativeRangeResidual data.forward x) z
    let L := (fderiv ℝ Xi (WithLp.toLp 2 p)).comp (euclideanProductInl _ _)
    ∃ hsub : B.toLinearMap.range = ⊤,
      actualNormalMap data hclean x p =
        (forwardOnResidualNormal (fderiv ℝ data.forward z) B).comp
          (frozenResidualNormalRightInverse B L hsub) := by
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let z := Xi (WithLp.toLp 2 p)
  let B := fderiv ℝ (derivativeRangeResidual data.forward x) z
  let L := (fderiv ℝ Xi (WithLp.toLp 2 p)).comp (euclideanProductInl _ _)
  have hsub : B.toLinearMap.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro a
    exact ⟨L a, congrArg (fun M => M a) hright⟩
  refine ⟨hsub, ?_⟩
  rw [actualNormalMap_eq_forward_comp_inverseNormal data hclean x p hc1]
  apply ContinuousLinearMap.ext
  intro a
  have ht := (rightInverseTangentRemainder B L hsub hright a).property
  change L a - frozenResidualKernelProjector B (L a) ∈ B.toLinearMap.ker at ht
  rw [hker] at ht
  have hz : fderiv ℝ data.forward z
      (L a - frozenResidualKernelProjector B (L a)) = 0 := ht
  change fderiv ℝ data.forward z (L a) =
    fderiv ℝ data.forward z (frozenResidualKernelProjector B (L a))
  simpa only [map_sub, sub_eq_zero] using hz

theorem normDet_actualNormalMap_eq_forward_over_residual
    (p : RawCoordinate data x)
    (hq : WithLp.toLp 2 p ∈ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hlocal : euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x =ᶠ[𝓝 (WithLp.toLp 2 p)]
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm)
    (hc1 : ContDiffAt ℝ 1 (euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x) (WithLp.toLp 2 p))
    (hker :
      (fderiv ℝ (derivativeRangeResidual data.forward x)
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x (WithLp.toLp 2 p))).toLinearMap.ker =
      (fderiv ℝ data.forward
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x (WithLp.toLp 2 p))).toLinearMap.ker) :
    let z := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x (WithLp.toLp 2 p)
    (actualNormalMap data hclean x p).toLinearMap.normDet =
      data.normalGram z / normalGramFactor
        (canonicalNormalRestriction (fderiv ℝ (derivativeRangeResidual data.forward x) z)) := by
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let z := Xi (WithLp.toLp 2 p)
  let B := fderiv ℝ (derivativeRangeResidual data.forward x) z
  let L := (fderiv ℝ Xi (WithLp.toLp 2 p)).comp (euclideanProductInl _ _)
  have hright : B.comp L = ContinuousLinearMap.id ℝ _ := by
    rw [show B.comp L = (B.comp (fderiv ℝ Xi (WithLp.toLp 2 p))).comp
      (euclideanProductInl _ _) from rfl]
    exact fderiv_derivativeRangeResidual_comp_fderiv_localInverse_comp_inl_eq_id
      data hclean x _ hq hlocal hc1
  obtain ⟨hsub, heq⟩ := actualNormalMap_eq_forward_comp_frozenNormal
    data hclean x p hc1 hker hright
  rw [heq]
  simp only [NSRSFibreSkeleton.normalGram, normalGramFactor_rankSelectedNormalRestriction_eq,
    div_eq_mul_inv]
  exact
    normDet_forward_comp_frozenResidualNormalRightInverse_eq_forward_over_residual
      (fderiv ℝ data.forward z) B L hker hsub hright

/-- The actual normal Gaussian coefficient on one F-derived owned zero-slice
neighbourhood. Target validity, C1, inverse germ and kernel equality are all
derived; none is supplied as a hypothesis of this existence theorem. -/
theorem exists_owned_zeroSlice_actualNormalMap_gram
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (alpha : ι) (hx : x ∈ data.stratum alpha) :
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    ∃ r : ℝ, 0 < r ∧ ∀ p : RawCoordinate data x,
      WithLp.toLp 2 p ∈ ball p0 r → p.1 = p0.fst →
      Xi (WithLp.toLp 2 p) ∈ data.stratum alpha ∧
      (actualNormalMap data hclean x p).toLinearMap.normDet =
        data.normalGram (Xi (WithLp.toLp 2 p)) /
          normalGramFactor (canonicalNormalRestriction
            (fderiv ℝ (derivativeRangeResidual data.forward x) (Xi (WithLp.toLp 2 p)))) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let chart := euclideanRankSelectedProductChart data.forward hf x
  let rawChart := rankSelectedOrthogonalProductChart data.forward hf x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ
    (fderiv ℝ data.forward x).toLinearMap.range
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
  obtain ⟨rC, hrC, htarget, hcell⟩ := exists_owned_euclideanLocalInverseC1Ball
    data hclean howner alpha hx eRaw.symm
  obtain ⟨rK, hrK, hkernel⟩ := exists_owned_frozenResidualKernel_iff_forwardKernel_ball
    data hclean howner alpha hx eRaw.symm
  refine ⟨min rC rK, lt_min hrC hrK, ?_⟩
  intro p hp hfst
  have hpC : WithLp.toLp 2 p ∈ ball p0 rC :=
    ball_subset_ball (min_le_left _ _) hp
  have hrawbase : WithLp.ofLp p0 = rawChart x := by
    change rankSelectedProductCoordinate data.forward hf x x = _
    rw [rankSelectedProductCoordinate_eq_chart]
  have hbasefst : p0.fst = (rawChart x).1 := congrArg Prod.fst hrawbase
  have hpK : p.2 ∈ ball (rawChart x).2 rK := by
    have hd := (WithLp.dist_snd_le (WithLp.toLp 2 p) p0).trans_lt
      ((Metric.mem_ball.mp hp).trans_le (min_le_right _ _))
    change dist p.2 (WithLp.ofLp p0).2 < rK at hd
    rwa [hrawbase] at hd
  have hpoint : Xi (WithLp.toLp 2 p) = rawChart.symm ((rawChart x).1, p.2) := by
    dsimp [Xi]
    rw [(hcell _ hpC).1, euclideanRankSelectedProductChart_symm_apply]
    congr 1
    apply Prod.ext
    · exact hfst.trans hbasefst
    · rfl
  have hlocal : Xi =ᶠ[𝓝 (WithLp.toLp 2 p)] chart.symm := by
    filter_upwards [isOpen_ball.mem_nhds hpC] with q hq
    exact (hcell q hq).1
  have hker : (fderiv ℝ (derivativeRangeResidual data.forward x)
      (Xi (WithLp.toLp 2 p))).toLinearMap.ker =
      (fderiv ℝ data.forward (Xi (WithLp.toLp 2 p))).toLinearMap.ker := by
    ext w
    change fderiv ℝ (derivativeRangeResidual data.forward x) (Xi (WithLp.toLp 2 p)) w = 0 ↔
      fderiv ℝ data.forward (Xi (WithLp.toLp 2 p)) w = 0
    rw [hpoint]
    exact hkernel p.2 hpK w
  refine ⟨(hcell _ hpC).2.2.mpr hfst, ?_⟩
  exact normDet_actualNormalMap_eq_forward_over_residual data hclean x p
    (htarget hpC) hlocal (hcell _ hpC).2.1 hker

end
end VPSP.P2ActualResidualNormalGram

#print axioms VPSP.P2ActualResidualNormalGram.actualNormalMap_eq_forward_comp_inverseNormal
#print axioms VPSP.P2ActualResidualNormalGram.actualNormalMap_eq_forward_comp_frozenNormal
#print axioms VPSP.P2ActualResidualNormalGram.normDet_actualNormalMap_eq_forward_over_residual
#print axioms VPSP.P2ActualResidualNormalGram.exists_owned_zeroSlice_actualNormalMap_gram
