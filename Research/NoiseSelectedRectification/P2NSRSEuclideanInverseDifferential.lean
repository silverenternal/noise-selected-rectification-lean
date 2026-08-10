import Research.NoiseSelectedRectification.P2NSRSEuclideanInverseRegularity
import Research.NoiseSelectedRectification.P2NSRSFrozenGramProjection
import Research.NoiseSelectedRectification.P2NSRSInverseVolumeFactorisation
import Research.NoiseSelectedRectification.P2NSRSInverseBlockVolume

/-!
# Pointwise inverse differential for Euclidean NSR-S coordinates

The fixed-level cancellation calculation needs more than the base strict IFT
derivative: at an arbitrary point of an owned cell, the derivative of the
Euclidean coordinate and that of its strict inverse must compose to the
identity.  This module proves exactly that local identity from the actual
chart target and a germ equality with the literal chart inverse.  It does not
yet take exterior products or identify the determinant with the fibre density.
-/

namespace VPSP.P2NSRSEuclideanInverseDifferential

open Filter Topology
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSFrozenGramProjection
open VPSP.P2NSRSInverseVolumeFactorisation
open VPSP.P2NSRSInverseBlockVolume

noncomputable section

/-- At every target point where the strict Euclidean local inverse agrees as a
germ with the actual IFT inverse, its Fréchet derivative is a right inverse
to the derivative of the actual Euclidean residual/tangent coordinate.  The
proof differentiates the genuine local identity `Psi ∘ Xi = id`; no inverse
matrix is postulated. -/
theorem fderiv_euclideanCoordinate_comp_fderiv_localInverse_eq_id
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (q : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (hq : q ∈ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hlocal : euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x =ᶠ[𝓝 q]
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm)
    (hc1 : ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q) :
    (fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x)
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x q)).comp
      (fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q) =
        ContinuousLinearMap.id ℝ
          (WithLp 2 ((fderiv ℝ data.forward x).toLinearMap.range ×
            (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Psi := euclideanRankSelectedProductCoordinate data.forward hf x
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let chart := euclideanRankSelectedProductChart data.forward hf x
  have hXi_q : Xi q = chart.symm q := by
    exact hlocal.self_of_nhds
  have hPsi_at_Xi : HasFDerivAt Psi (fderiv ℝ Psi (Xi q)) (Xi q) := by
    exact (contDiff_euclideanRankSelectedProductCoordinate data.forward hf x).differentiable
      one_ne_zero (Xi q) |>.hasFDerivAt
  have hXi_at_q : HasFDerivAt Xi (fderiv ℝ Xi q) q :=
    hc1.differentiableAt_one.hasFDerivAt
  have hcomposition : HasFDerivAt (Psi ∘ Xi)
      ((fderiv ℝ Psi (Xi q)).comp (fderiv ℝ Xi q)) q := by
    exact hPsi_at_Xi.comp q hXi_at_q
  have htarget_nhds : chart.target ∈ 𝓝 q :=
    chart.open_target.mem_nhds hq
  have hidentity : Psi ∘ Xi =ᶠ[𝓝 q] id := by
    filter_upwards [hlocal, htarget_nhds] with t ht htarget
    change Psi (Xi t) = t
    change euclideanRankSelectedProductCoordinate data.forward hf x
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x t) = t
    rw [ht]
    rw [← euclideanRankSelectedProductChart_apply]
    exact chart.right_inv htarget
  have hid : HasFDerivAt (Psi ∘ Xi)
      (ContinuousLinearMap.id ℝ _) q := by
    exact (hasFDerivAt_id q).congr_of_eventuallyEq hidentity
  exact hcomposition.unique hid

/-- The same literal local inverse also differentiates to a *left* inverse on
the ambient side.  This is not inferred from an equal-dimension slogan: the
proof pulls the inverse/chart germ agreement back through the continuous
coordinate and differentiates `Xi ∘ Psi = id` on the genuine chart source.
Together with `fderiv_euclideanCoordinate_comp_fderiv_localInverse_eq_id`, it
is the two-sided differential input needed before any normal/tangent block or
Jacobian cancellation can be asserted. -/
theorem fderiv_localInverse_comp_fderiv_euclideanCoordinate_eq_id
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (q : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (hq : q ∈ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hlocal : euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x =ᶠ[𝓝 q]
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm)
    (hc1 : ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q) :
    (fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x) q).comp
      (fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x)
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x q)) =
        ContinuousLinearMap.id ℝ (NSRSAmbient d) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Psi := euclideanRankSelectedProductCoordinate data.forward hf x
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let chart := euclideanRankSelectedProductChart data.forward hf x
  have hXi_q : Xi q = chart.symm q := hlocal.self_of_nhds
  have hPsi_Xi_q : Psi (Xi q) = q := by
    rw [hXi_q]
    change chart (chart.symm q) = q
    exact chart.right_inv hq
  have hsource : Xi q ∈ chart.source := by
    rw [hXi_q]
    exact chart.map_target hq
  have hPsi_at_Xi : HasFDerivAt Psi (fderiv ℝ Psi (Xi q)) (Xi q) := by
    exact (contDiff_euclideanRankSelectedProductCoordinate data.forward hf x).differentiable
      one_ne_zero (Xi q) |>.hasFDerivAt
  have hXi_at_q : HasFDerivAt Xi (fderiv ℝ Xi q) q :=
    hc1.differentiableAt_one.hasFDerivAt
  have hcomposition : HasFDerivAt (Xi ∘ Psi)
      ((fderiv ℝ Xi q).comp (fderiv ℝ Psi (Xi q))) (Xi q) := by
    have hXi_at_Psi : HasFDerivAt Xi (fderiv ℝ Xi q) (Psi (Xi q)) := by
      simpa [hPsi_Xi_q] using hXi_at_q
    exact hXi_at_Psi.comp (Xi q) hPsi_at_Xi
  have hPsi_cont : Continuous Psi :=
    (contDiff_euclideanRankSelectedProductCoordinate data.forward hf x).continuous
  have hPsi_cont_at : ContinuousAt Psi (Xi q) := hPsi_cont.continuousAt
  have hlocal_mem : {t | Xi t = chart.symm t} ∈ 𝓝 q := by
    exact hlocal
  have hlocal_at_Psi : {t | Xi t = chart.symm t} ∈ 𝓝 (Psi (Xi q)) := by
    simpa [hPsi_Xi_q] using hlocal_mem
  have hpull : {p | Psi p ∈ {t | Xi t = chart.symm t}} ∈ 𝓝 (Xi q) := by
    exact hPsi_cont_at.preimage_mem_nhds hlocal_at_Psi
  have hidentity : Xi ∘ Psi =ᶠ[𝓝 (Xi q)] id := by
    filter_upwards [hpull, chart.eventually_left_inverse hsource] with p hp hchart
    change Xi (Psi p) = p
    rw [hp]
    exact hchart
  have hid : HasFDerivAt (Xi ∘ Psi) (ContinuousLinearMap.id ℝ _) (Xi q) := by
    exact (hasFDerivAt_id (Xi q)).congr_of_eventuallyEq hidentity
  exact hcomposition.unique hid

/-- The first C6 block, expressed without choosing a normal frame.  The live
derivative of the frozen projected residual, evaluated at the physical point
`Xi(q)`, sends the inverse differential back to the literal first `WithLp`
coordinate projection.  This is a pointwise identity on the actual chart,
not a frozen-base approximation. -/
theorem fderiv_derivativeRangeResidual_comp_fderiv_localInverse_eq_euclideanProductFst
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (q : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (hq : q ∈ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hlocal : euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x =ᶠ[𝓝 q]
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm)
    (hc1 : ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q) :
    (fderiv ℝ (derivativeRangeResidual data.forward x)
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x q)).comp
      (fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q) =
        euclideanProductFst ((fderiv ℝ data.forward x).toLinearMap.range)
          ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Psi := euclideanRankSelectedProductCoordinate data.forward hf x
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let P := euclideanProductFst ((fderiv ℝ data.forward x).toLinearMap.range)
    ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
  have hfirst : P.comp (fderiv ℝ Psi (Xi q)) =
      fderiv ℝ (derivativeRangeResidual data.forward x) (Xi q) := by
    exact euclideanProductFst_comp_fderiv_euclideanRankSelectedProductCoordinate
      data.forward hf x (Xi q)
  have hright := fderiv_euclideanCoordinate_comp_fderiv_localInverse_eq_id
    data hclean x q hq hlocal hc1
  rw [← hfirst]
  rw [ContinuousLinearMap.comp_assoc, hright]
  simp [P]

/-- Pure normal input is recovered by the live residual derivative after the
strict inverse differential.  With the paper notation this is the
`D R B = I` half of C6. -/
theorem fderiv_derivativeRangeResidual_comp_fderiv_localInverse_comp_inl_eq_id
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (q : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (hq : q ∈ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hlocal : euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x =ᶠ[𝓝 q]
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm)
    (hc1 : ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q) :
    ((fderiv ℝ (derivativeRangeResidual data.forward x)
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x q)).comp
      (fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q)).comp
        (euclideanProductInl ((fderiv ℝ data.forward x).toLinearMap.range)
          ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) =
      ContinuousLinearMap.id ℝ ((fderiv ℝ data.forward x).toLinearMap.range) := by
  rw [fderiv_derivativeRangeResidual_comp_fderiv_localInverse_eq_euclideanProductFst
    data hclean x q hq hlocal hc1]
  exact euclideanProductFst_comp_inl _ _

/-- Pure tangent input is annihilated by the live residual derivative after
the strict inverse differential.  With the paper notation this is the
`D R A = 0` half of C6. -/
theorem fderiv_derivativeRangeResidual_comp_fderiv_localInverse_comp_inr_eq_zero
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (q : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (hq : q ∈ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hlocal : euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x =ᶠ[𝓝 q]
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm)
    (hc1 : ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q) :
    ((fderiv ℝ (derivativeRangeResidual data.forward x)
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x q)).comp
      (fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q)).comp
        (euclideanProductInr ((fderiv ℝ data.forward x).toLinearMap.range)
          ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) = 0 := by
  rw [fderiv_derivativeRangeResidual_comp_fderiv_localInverse_eq_euclideanProductFst
    data hclean x q hq hlocal hc1]
  exact euclideanProductFst_comp_inr _ _

/-- The tangent block of the actual strict Euclidean inverse has image equal
to the kernel of the live frozen residual derivative.  The forward inclusion
is C6; the reverse inclusion uses the *other* local differential identity to
pull a residual-kernel vector back to a coordinate vector with zero first
block.  This closes the tangent-completeness part of C1 for the C3 volume
factorisation. -/
theorem range_fderiv_localInverse_tangentBlock_eq_frozenResidual_ker
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (q : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (hq : q ∈ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hlocal : euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x =ᶠ[𝓝 q]
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm)
    (hc1 : ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q) :
    let z := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x q
    let B := fderiv ℝ (derivativeRangeResidual data.forward x) z
    let D := fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x) q
    let T := D.comp
      (euclideanProductInr ((fderiv ℝ data.forward x).toLinearMap.range)
        ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    T.toLinearMap.range = B.toLinearMap.ker := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let z := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x q
  let B := fderiv ℝ (derivativeRangeResidual data.forward x) z
  let D := fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x) q
  let T := D.comp
    (euclideanProductInr ((fderiv ℝ data.forward x).toLinearMap.range)
      ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
  apply le_antisymm
  · intro y hy
    obtain ⟨k, rfl⟩ := hy
    rw [LinearMap.mem_ker]
    have hzero := fderiv_derivativeRangeResidual_comp_fderiv_localInverse_comp_inr_eq_zero
      data hclean x q hq hlocal hc1
    have happly := congrArg (fun M :
        ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) →L[ℝ]
          (fderiv ℝ data.forward x).toLinearMap.range => M k) hzero
    simpa [B, D, T, ContinuousLinearMap.comp_apply] using happly
  · intro y hy
    rw [LinearMap.mem_ker] at hy
    let C := fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward hf x) z
    let p := C y
    let k : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ
        ((fderiv ℝ data.forward x).toLinearMap.range)
        ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) p).2
    refine ⟨k, ?_⟩
    have hfst_map :
        (euclideanProductFst ((fderiv ℝ data.forward x).toLinearMap.range)
          ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)).comp C = B := by
      dsimp [C, B]
      exact euclideanProductFst_comp_fderiv_euclideanRankSelectedProductCoordinate
        data.forward hf x z
    have hfst :
        euclideanProductFst ((fderiv ℝ data.forward x).toLinearMap.range)
          ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) p = 0 := by
      have happly := congrArg (fun M : NSRSAmbient d →L[ℝ]
          (fderiv ℝ data.forward x).toLinearMap.range => M y) hfst_map
      simpa [p, C, B, ContinuousLinearMap.comp_apply] using happly.trans hy
    have hp : p = euclideanProductInr ((fderiv ℝ data.forward x).toLinearMap.range)
        ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) k := by
      exact euclideanProduct_eq_inr_of_fst_eq_zero _ _ p hfst
    have hid := fderiv_localInverse_comp_fderiv_euclideanCoordinate_eq_id
      data hclean x q hq hlocal hc1
    have happly := congrArg (fun M : NSRSAmbient d →L[ℝ] NSRSAmbient d => M y) hid
    calc
      T k = D (euclideanProductInr ((fderiv ℝ data.forward x).toLinearMap.range)
          ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) k) := rfl
      _ = D p := by rw [hp]
      _ = y := by simpa [D, C, p, ContinuousLinearMap.comp_apply] using happly

/-- The Euclidean inverse-chart tangent block is the true forward tangent
space whenever the live frozen-residual and forward kernels agree at the
same physical point.  This is the C1 bridge used by the normal-rescaling
calculation: it promotes the already checked inverse-chart range identity,
but neither freezes the forward derivative nor introduces a normal frame. -/
theorem range_fderiv_localInverse_tangentBlock_eq_forward_ker_of_kernel_eq
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (q : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (hq : q ∈ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hlocal : euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x =ᶠ[𝓝 q]
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm)
    (hc1 : ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q)
    (hkernel :
      (fderiv ℝ (derivativeRangeResidual data.forward x)
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x q)).toLinearMap.ker =
        (fderiv ℝ data.forward
          (euclideanRankSelectedProductCoordinateLocalInverse data.forward
            (hclean.1.of_le (by norm_num)) x q)).toLinearMap.ker) :
    let z := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x q
    let D := fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x) q
    let T := D.comp
      (euclideanProductInr ((fderiv ℝ data.forward x).toLinearMap.range)
        ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    T.toLinearMap.range = (fderiv ℝ data.forward z).toLinearMap.ker := by
  let z := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x q
  let D := fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x) q
  let T := D.comp
    (euclideanProductInr ((fderiv ℝ data.forward x).toLinearMap.range)
      ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
  change T.toLinearMap.range = (fderiv ℝ data.forward z).toLinearMap.ker
  calc
    T.toLinearMap.range =
        (fderiv ℝ (derivativeRangeResidual data.forward x) z).toLinearMap.ker := by
          simpa [z, D, T] using
            (range_fderiv_localInverse_tangentBlock_eq_frozenResidual_ker
              data hclean x q hq hlocal hc1)
    _ = (fderiv ℝ data.forward z).toLinearMap.ker := by
      simpa [z] using hkernel

/-- The C1 range bridge has the expected differential consequence: the true
forward derivative kills the whole Euclidean inverse-chart tangent block.
The kernel equality is kept explicit, so later owned-cell code must supply it
at the same physical point instead of silently substituting a base-point
kernel. -/
theorem fderiv_forward_comp_fderiv_localInverse_tangentBlock_eq_zero_of_kernel_eq
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (q : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (hq : q ∈ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hlocal : euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x =ᶠ[𝓝 q]
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm)
    (hc1 : ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q)
    (hkernel :
      (fderiv ℝ (derivativeRangeResidual data.forward x)
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x q)).toLinearMap.ker =
        (fderiv ℝ data.forward
          (euclideanRankSelectedProductCoordinateLocalInverse data.forward
            (hclean.1.of_le (by norm_num)) x q)).toLinearMap.ker) :
    let z := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x q
    let D := fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x) q
    let T := D.comp
      (euclideanProductInr ((fderiv ℝ data.forward x).toLinearMap.range)
        ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (fderiv ℝ data.forward z).comp T = 0 := by
  let z := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x q
  let D := fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x) q
  let T := D.comp
    (euclideanProductInr ((fderiv ℝ data.forward x).toLinearMap.range)
      ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
  have hrange : T.toLinearMap.range = (fderiv ℝ data.forward z).toLinearMap.ker := by
    simpa [z, D, T] using
      (range_fderiv_localInverse_tangentBlock_eq_forward_ker_of_kernel_eq
        data hclean x q hq hlocal hc1 hkernel)
  apply ContinuousLinearMap.ext
  intro k
  have hmem : T k ∈ (fderiv ℝ data.forward z).toLinearMap.ker := by
    rw [← hrange]
    exact LinearMap.mem_range_self T.toLinearMap k
  simpa [z, T, ContinuousLinearMap.comp_apply] using hmem

/-- The complete tangent block promoted to a continuous linear equivalence
onto the live frozen residual kernel.  Both injectivity and surjectivity are
proved from the two actual inverse-differential identities and the preceding
range theorem; no frame, basis, or dimension-only replacement is used. -/
noncomputable def fderivLocalInverseTangentEquiv
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (q : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (hq : q ∈ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hlocal : euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x =ᶠ[𝓝 q]
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm)
    (hc1 : ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q) :
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker ≃L[ℝ]
      ((fderiv ℝ (derivativeRangeResidual data.forward x)
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x q)).toLinearMap.ker) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let z := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x q
  let B := fderiv ℝ (derivativeRangeResidual data.forward x) z
  let D := fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x) q
  let T := D.comp
    (euclideanProductInr ((fderiv ℝ data.forward x).toLinearMap.range)
      ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
  let restricted : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker →L[ℝ]
      B.toLinearMap.ker :=
    T.codRestrict B.toLinearMap.ker (fun k => by
      rw [← range_fderiv_localInverse_tangentBlock_eq_frozenResidual_ker
        data hclean x q hq hlocal hc1]
      exact LinearMap.mem_range_self T.toLinearMap k)
  apply ContinuousLinearEquiv.ofBijective restricted
  · rw [ContinuousLinearMap.ker_codRestrict]
    apply LinearMap.ker_eq_bot.mpr
    intro a b hab
    apply euclideanProductInr_injective
      ((fderiv ℝ data.forward x).toLinearMap.range)
      ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    have hD : D (euclideanProductInr ((fderiv ℝ data.forward x).toLinearMap.range)
        ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) a) =
        D (euclideanProductInr ((fderiv ℝ data.forward x).toLinearMap.range)
          ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) b) := by
      exact hab
    let C := fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward hf x) z
    have hCD := fderiv_euclideanCoordinate_comp_fderiv_localInverse_eq_id
      data hclean x q hq hlocal hc1
    calc
      euclideanProductInr ((fderiv ℝ data.forward x).toLinearMap.range)
          ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) a =
          C (D (euclideanProductInr ((fderiv ℝ data.forward x).toLinearMap.range)
            ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) a)) := by
              simpa [C, ContinuousLinearMap.comp_apply] using congrArg
                (fun M : WithLp 2 ((fderiv ℝ data.forward x).toLinearMap.range ×
                  (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) →L[ℝ]
                    WithLp 2 ((fderiv ℝ data.forward x).toLinearMap.range ×
                      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) =>
                  M (euclideanProductInr ((fderiv ℝ data.forward x).toLinearMap.range)
                    ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) a)) hCD.symm
      _ = C (D (euclideanProductInr ((fderiv ℝ data.forward x).toLinearMap.range)
          ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) b)) := by rw [hD]
      _ = euclideanProductInr ((fderiv ℝ data.forward x).toLinearMap.range)
          ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) b := by
            simpa [C, ContinuousLinearMap.comp_apply] using congrArg
              (fun M : WithLp 2 ((fderiv ℝ data.forward x).toLinearMap.range ×
                (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) →L[ℝ]
                  WithLp 2 ((fderiv ℝ data.forward x).toLinearMap.range ×
                    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) =>
                M (euclideanProductInr ((fderiv ℝ data.forward x).toLinearMap.range)
                  ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) b)) hCD
  · apply LinearMap.range_eq_top.mpr
    intro t
    have ht : (t : NSRSAmbient d) ∈ T.toLinearMap.range := by
      rw [range_fderiv_localInverse_tangentBlock_eq_frozenResidual_ker
        data hclean x q hq hlocal hc1]
      exact t.property
    obtain ⟨k, hk⟩ := ht
    refine ⟨k, ?_⟩
    apply Subtype.ext
    exact hk

/-- The promoted tangent equivalence has exactly the original inverse-chart
tangent derivative as its ambient representative. -/
theorem fderivLocalInverseTangentEquiv_apply_coe
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (q : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (hq : q ∈ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hlocal : euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x =ᶠ[𝓝 q]
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm)
    (hc1 : ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q)
    (k : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) :
    ((fderivLocalInverseTangentEquiv data hclean x q hq hlocal hc1 k :
      (fderiv ℝ (derivativeRangeResidual data.forward x)
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x q)).toLinearMap.ker) : NSRSAmbient d) =
      (fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q)
        (euclideanProductInr ((fderiv ℝ data.forward x).toLinearMap.range)
          ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) k) := by
  rfl

/-- The C6 normal block, projected by the explicit Gram formula, is a true
right inverse of the live residual derivative.  This is the C7 algebraic
bridge on the actual Euclidean inverse chart: the projection is identified by
the verified finite-dimensional `B†(BB†)⁻¹B` construction, not by a selected
normal frame.  The remaining C7 work is metric-volume identification of this
normal right inverse. -/
theorem fderiv_derivativeRangeResidual_comp_projected_normalInverse_eq_id
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (q : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (hq : q ∈ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hlocal : euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x =ᶠ[𝓝 q]
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm)
    (hc1 : ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q) :
    let z := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x q
    let B := fderiv ℝ (derivativeRangeResidual data.forward x) z
    let L := (fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x) q).comp
        (euclideanProductInl ((fderiv ℝ data.forward x).toLinearMap.range)
          ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    B.comp ((frozenResidualKernelProjector B).comp L) =
      ContinuousLinearMap.id ℝ ((fderiv ℝ data.forward x).toLinearMap.range) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let z := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x q
  let B := fderiv ℝ (derivativeRangeResidual data.forward x) z
  let L := (fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x) q).comp
    (euclideanProductInl ((fderiv ℝ data.forward x).toLinearMap.range)
      ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
  have hright : B.comp L = ContinuousLinearMap.id ℝ _ := by
    dsimp [B, L, z]
    rw [← ContinuousLinearMap.comp_assoc]
    exact fderiv_derivativeRangeResidual_comp_fderiv_localInverse_comp_inl_eq_id
      data hclean x q hq hlocal hc1
  have hsubmersion : B.toLinearMap.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro a
    refine ⟨L a, ?_⟩
    have happly := congrArg (fun T : (fderiv ℝ data.forward x).toLinearMap.range →L[ℝ]
        (fderiv ℝ data.forward x).toLinearMap.range => T a) hright
    simpa [ContinuousLinearMap.comp_apply] using happly
  exact comp_frozenResidualKernelProjector_comp_rightInverse_eq_id_of_submersion
    B L hsubmersion hright

/-- On the actual Euclidean inverse chart, the Gram-projected C6 normal block
is exactly the intrinsic inverse of the *live* residual normal restriction.
This is stronger than the preceding right-inverse statement: it rules out a
hidden complement choice before the remaining C3 exterior-volume argument. -/
theorem fderiv_projected_normalInverse_eq_intrinsic_normalInverse
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (q : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (hq : q ∈ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hlocal : euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x =ᶠ[𝓝 q]
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm)
    (hc1 : ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q) :
    let z := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x q
    let B := fderiv ℝ (derivativeRangeResidual data.forward x) z
    let L := (fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x) q).comp
        (euclideanProductInl ((fderiv ℝ data.forward x).toLinearMap.range)
          ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    let hsubmersion : B.toLinearMap.range = ⊤ :=
      LinearMap.range_eq_top.mpr (fun a => ⟨L a, by
        have hright := fderiv_derivativeRangeResidual_comp_fderiv_localInverse_comp_inl_eq_id
          data hclean x q hq hlocal hc1
        have happly := congrArg (fun T : (fderiv ℝ data.forward x).toLinearMap.range →L[ℝ]
            (fderiv ℝ data.forward x).toLinearMap.range => T a) hright
        simpa [B, L, ContinuousLinearMap.comp_apply] using happly⟩)
    (frozenResidualNormalRightInverse B L hsubmersion).toLinearMap =
      (VPSP.P1FiniteDimensionalSubmersionNormal.canonicalNormalRestrictionEquiv
        B hsubmersion).symm.toLinearMap := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let z := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x q
  let B := fderiv ℝ (derivativeRangeResidual data.forward x) z
  let L := (fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x) q).comp
    (euclideanProductInl ((fderiv ℝ data.forward x).toLinearMap.range)
      ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
  have hright : B.comp L = ContinuousLinearMap.id ℝ _ := by
    dsimp [B, L, z]
    rw [← ContinuousLinearMap.comp_assoc]
    exact fderiv_derivativeRangeResidual_comp_fderiv_localInverse_comp_inl_eq_id
      data hclean x q hq hlocal hc1
  have hsubmersion : B.toLinearMap.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro a
    refine ⟨L a, ?_⟩
    have happly := congrArg (fun T : (fderiv ℝ data.forward x).toLinearMap.range →L[ℝ]
        (fderiv ℝ data.forward x).toLinearMap.range => T a) hright
    simpa [ContinuousLinearMap.comp_apply] using happly
  exact frozenResidualNormalRightInverse_eq_canonicalNormalRestrictionEquiv_symm
    B L hsubmersion hright

/-- The actual strict Euclidean inverse derivative has the exact C3
normal--tangent--shear factorisation.  Its normal inverse is the intrinsic
inverse of the live residual normal restriction; its tangent block is the
actual inverse-chart tangent derivative; and its only off-diagonal term is
the typed, unit-volume shear derived from that same derivative. -/
theorem fderiv_localInverse_eq_normalTangentShear
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (q : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (hq : q ∈ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hlocal : euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x =ᶠ[𝓝 q]
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm)
    (hc1 : ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let z := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x q
    let B := fderiv ℝ (derivativeRangeResidual data.forward x) z
    let L := (fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x) q).comp
      (euclideanProductInl ((fderiv ℝ data.forward x).toLinearMap.range)
        ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    let hsubmersion : B.toLinearMap.range = ⊤ :=
      LinearMap.range_eq_top.mpr (fun a => ⟨L a, by
        have hright := fderiv_derivativeRangeResidual_comp_fderiv_localInverse_comp_inl_eq_id
          data hclean x q hq hlocal hc1
        have happly := congrArg (fun T : (fderiv ℝ data.forward x).toLinearMap.range →L[ℝ]
            (fderiv ℝ data.forward x).toLinearMap.range => T a) hright
        simpa [B, L, ContinuousLinearMap.comp_apply] using happly⟩)
    let tangentEquiv := fderivLocalInverseTangentEquiv data hclean x q hq hlocal hc1
    let D := fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x) q
    D = (VPSP.P2NSRSResidualNormalTangentAssembly.canonicalResidualNormalKernelAssembly B).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((normalTangentBlockEquiv B hsubmersion tangentEquiv).toContinuousLinearMap.comp
        (VPSP.P2NSRSEuclideanProductShear.euclideanProductShear
          ((fderiv ℝ data.forward x).toLinearMap.range)
          ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
          (rightInverseShearParameter B L hsubmersion
            (fderiv_derivativeRangeResidual_comp_fderiv_localInverse_comp_inl_eq_id
              data hclean x q hq hlocal hc1)
            tangentEquiv))) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let z := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x q
  let B := fderiv ℝ (derivativeRangeResidual data.forward x) z
  let L := (fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x) q).comp
    (euclideanProductInl ((fderiv ℝ data.forward x).toLinearMap.range)
      ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
  have hright : B.comp L = ContinuousLinearMap.id ℝ _ := by
    dsimp [B, L, z]
    rw [← ContinuousLinearMap.comp_assoc]
    exact fderiv_derivativeRangeResidual_comp_fderiv_localInverse_comp_inl_eq_id
      data hclean x q hq hlocal hc1
  have hsubmersion : B.toLinearMap.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro a
    exact ⟨L a, by
      have happly := congrArg (fun T : (fderiv ℝ data.forward x).toLinearMap.range →L[ℝ]
          (fderiv ℝ data.forward x).toLinearMap.range => T a) hright
      simpa [ContinuousLinearMap.comp_apply] using happly⟩
  let tangentEquiv := fderivLocalInverseTangentEquiv data hclean x q hq hlocal hc1
  let D := fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x) q
  apply inverseDerivative_eq_normalTangentShear B L hsubmersion hright tangentEquiv D
  · rfl
  · apply ContinuousLinearMap.ext
    intro k
    exact (fderivLocalInverseTangentEquiv_apply_coe data hclean x q hq hlocal hc1 k).symm

/-- Metric-Jacobian form of the actual C3 factorisation.  This is a local
linear statement only: the remaining analytic work is to identify the
tangent factor by the fixed-slice area formula and dominate its noncompact
assembly by the one intrinsic budget. -/
theorem normDet_fderiv_localInverse_eq_normalInverse_mul_tangent
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (q : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (hq : q ∈ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hlocal : euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x =ᶠ[𝓝 q]
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm)
    (hc1 : ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let z := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x q
    let B := fderiv ℝ (derivativeRangeResidual data.forward x) z
    let L := (fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x) q).comp
      (euclideanProductInl ((fderiv ℝ data.forward x).toLinearMap.range)
        ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    let hsubmersion : B.toLinearMap.range = ⊤ :=
      LinearMap.range_eq_top.mpr (fun a => ⟨L a, by
        have hright := fderiv_derivativeRangeResidual_comp_fderiv_localInverse_comp_inl_eq_id
          data hclean x q hq hlocal hc1
        have happly := congrArg (fun T : (fderiv ℝ data.forward x).toLinearMap.range →L[ℝ]
            (fderiv ℝ data.forward x).toLinearMap.range => T a) hright
        simpa [B, L, ContinuousLinearMap.comp_apply] using happly⟩)
    let tangentEquiv := fderivLocalInverseTangentEquiv data hclean x q hq hlocal hc1
    let D := fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x) q
    D.toLinearMap.normDet =
      (VPSP.P1FiniteDimensionalSubmersionNormal.canonicalNormalRestrictionEquiv
        B hsubmersion).symm.toLinearMap.normDet *
        tangentEquiv.toContinuousLinearMap.toLinearMap.normDet := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let z := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x q
  let B := fderiv ℝ (derivativeRangeResidual data.forward x) z
  let L := (fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x) q).comp
    (euclideanProductInl ((fderiv ℝ data.forward x).toLinearMap.range)
      ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
  have hright : B.comp L = ContinuousLinearMap.id ℝ _ := by
    dsimp [B, L, z]
    rw [← ContinuousLinearMap.comp_assoc]
    exact fderiv_derivativeRangeResidual_comp_fderiv_localInverse_comp_inl_eq_id
      data hclean x q hq hlocal hc1
  have hsubmersion : B.toLinearMap.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro a
    exact ⟨L a, by
      have happly := congrArg (fun T : (fderiv ℝ data.forward x).toLinearMap.range →L[ℝ]
          (fderiv ℝ data.forward x).toLinearMap.range => T a) hright
      simpa [ContinuousLinearMap.comp_apply] using happly⟩
  let tangentEquiv := fderivLocalInverseTangentEquiv data hclean x q hq hlocal hc1
  let D := fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x) q
  apply normDet_inverseDerivative_eq_normalInverse_mul_tangent B L hsubmersion hright tangentEquiv D
  · rfl
  · apply ContinuousLinearMap.ext
    intro k
    exact (fderivLocalInverseTangentEquiv_apply_coe data hclean x q hq hlocal hc1 k).symm

/-- The reciprocal normal-Gram version of the local C3 Jacobian identity.
Together with the fixed-slice metric Jacobian, this is the exact local
`J_tangent / J_residual` coefficient; no normal coefficient is frozen. -/
theorem normDet_fderiv_localInverse_eq_inv_normalGram_mul_tangent
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (q : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (hq : q ∈ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hlocal : euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x =ᶠ[𝓝 q]
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm)
    (hc1 : ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let z := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x q
    let B := fderiv ℝ (derivativeRangeResidual data.forward x) z
    let L := (fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x) q).comp
      (euclideanProductInl ((fderiv ℝ data.forward x).toLinearMap.range)
        ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    let hsubmersion : B.toLinearMap.range = ⊤ :=
      LinearMap.range_eq_top.mpr (fun a => ⟨L a, by
        have hright := fderiv_derivativeRangeResidual_comp_fderiv_localInverse_comp_inl_eq_id
          data hclean x q hq hlocal hc1
        have happly := congrArg (fun T : (fderiv ℝ data.forward x).toLinearMap.range →L[ℝ]
            (fderiv ℝ data.forward x).toLinearMap.range => T a) hright
        simpa [B, L, ContinuousLinearMap.comp_apply] using happly⟩)
    let tangentEquiv := fderivLocalInverseTangentEquiv data hclean x q hq hlocal hc1
    let D := fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x) q
    D.toLinearMap.normDet =
      (VPSP.P1RectangularNormalGram.normalGramFactor
        (VPSP.P1FiniteDimensionalSubmersionNormal.canonicalNormalRestriction B))⁻¹ *
        tangentEquiv.toContinuousLinearMap.toLinearMap.normDet := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let z := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x q
  let B := fderiv ℝ (derivativeRangeResidual data.forward x) z
  let L := (fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x) q).comp
    (euclideanProductInl ((fderiv ℝ data.forward x).toLinearMap.range)
      ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
  have hright : B.comp L = ContinuousLinearMap.id ℝ _ := by
    dsimp [B, L, z]
    rw [← ContinuousLinearMap.comp_assoc]
    exact fderiv_derivativeRangeResidual_comp_fderiv_localInverse_comp_inl_eq_id
      data hclean x q hq hlocal hc1
  have hsubmersion : B.toLinearMap.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro a
    exact ⟨L a, by
      have happly := congrArg (fun T : (fderiv ℝ data.forward x).toLinearMap.range →L[ℝ]
          (fderiv ℝ data.forward x).toLinearMap.range => T a) hright
      simpa [ContinuousLinearMap.comp_apply] using happly⟩
  let tangentEquiv := fderivLocalInverseTangentEquiv data hclean x q hq hlocal hc1
  let D := fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x) q
  change D.toLinearMap.normDet =
    (VPSP.P1RectangularNormalGram.normalGramFactor
      (VPSP.P1FiniteDimensionalSubmersionNormal.canonicalNormalRestriction B))⁻¹ *
      tangentEquiv.toContinuousLinearMap.toLinearMap.normDet
  calc
    D.toLinearMap.normDet =
        (VPSP.P1FiniteDimensionalSubmersionNormal.canonicalNormalRestrictionEquiv
          B hsubmersion).symm.toLinearMap.normDet *
          tangentEquiv.toContinuousLinearMap.toLinearMap.normDet := by
      apply normDet_inverseDerivative_eq_normalInverse_mul_tangent
        B L hsubmersion hright tangentEquiv D
      · rfl
      · apply ContinuousLinearMap.ext
        intro k
        exact (fderivLocalInverseTangentEquiv_apply_coe data hclean x q hq hlocal hc1 k).symm
    _ = _ := by
      rw [normDet_intrinsicNormalInverse_eq_inv_normalGram B L hsubmersion hright]

/-- Both inverse differential identities hold throughout one literal-owned
Euclidean ball, not only at its centre.  The radius is selected by intersecting
the independently derived owned C¹ ball with the genuine inverse/chart germ
agreement neighbourhood.  Hence the local diffeomorphism statement remains
tied to the actual chart target and literal stratum ownership. -/
theorem exists_owned_euclideanLocalInverseDifferentialBall
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d) :
    ∃ r : ℝ, 0 < r ∧
      let q0 := euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x
      let U := Metric.ball q0 r
      U ⊆ (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).target ∧
      ∀ q ∈ U,
        ContDiffAt ℝ 1
          (euclideanRankSelectedProductCoordinateLocalInverse data.forward
            (hclean.1.of_le (by norm_num)) x) q ∧
        (fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x)
          (euclideanRankSelectedProductCoordinateLocalInverse data.forward
            (hclean.1.of_le (by norm_num)) x q)).comp
        (fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward
            (hclean.1.of_le (by norm_num)) x) q) =
            ContinuousLinearMap.id ℝ
              (WithLp 2 ((fderiv ℝ data.forward x).toLinearMap.range ×
                (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) ∧
        (fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x) q).comp
          (fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) x)
            (euclideanRankSelectedProductCoordinateLocalInverse data.forward
              (hclean.1.of_le (by norm_num)) x q)) =
            ContinuousLinearMap.id ℝ (NSRSAmbient d) ∧
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x q ∈ data.stratum alpha ↔
          q.fst = derivativeRangeProjection (fderiv ℝ data.forward x)
            (data.forward x)) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  rcases VPSP.P2NSRSEuclideanInverseRegularity.exists_owned_euclideanLocalInverseC1Ball
      data hclean howner alpha hx target_to_ambient with
    ⟨r1, hr1, htarget1, hcell1⟩
  have hagree : {q |
      euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x q =
        (euclideanRankSelectedProductChart data.forward hf x).symm q} ∈ 𝓝 q0 := by
    exact eventuallyEq_euclideanLocalInverse_euclideanChart_symm data.forward hf x
  rcases Metric.mem_nhds_iff.mp hagree with ⟨ragree, hragree, hagreeBall⟩
  let r := min r1 (ragree / 2)
  have hr : 0 < r := lt_min hr1 (by linarith)
  have hr_le_r1 : r ≤ r1 := min_le_left _ _
  have hr_lt_agree : r < ragree := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨r, hr, ?_, ?_⟩
  · intro q hq
    exact htarget1 (Metric.ball_subset_ball hr_le_r1 hq)
  · intro q hq
    have hq1 : q ∈ Metric.ball q0 r1 :=
      Metric.ball_subset_ball hr_le_r1 hq
    have hc1 := (hcell1 q hq1).2.1
    have hlocal : euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x =ᶠ[𝓝 q]
        (euclideanRankSelectedProductChart data.forward hf x).symm := by
      apply Filter.mem_of_superset
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr
          (lt_trans (Metric.mem_ball.mp hq) hr_lt_agree)))
      exact hagreeBall
    refine ⟨hc1, ?_, ?_, (hcell1 q hq1).2.2⟩
    · exact fderiv_euclideanCoordinate_comp_fderiv_localInverse_eq_id
        data hclean x q (htarget1 hq1) hlocal hc1
    · exact fderiv_localInverse_comp_fderiv_euclideanCoordinate_eq_id
        data hclean x q (htarget1 hq1) hlocal hc1

end

end VPSP.P2NSRSEuclideanInverseDifferential

#print axioms VPSP.P2NSRSEuclideanInverseDifferential.fderiv_euclideanCoordinate_comp_fderiv_localInverse_eq_id
#print axioms VPSP.P2NSRSEuclideanInverseDifferential.fderiv_localInverse_comp_fderiv_euclideanCoordinate_eq_id
#print axioms VPSP.P2NSRSEuclideanInverseDifferential.fderiv_derivativeRangeResidual_comp_fderiv_localInverse_eq_euclideanProductFst
#print axioms VPSP.P2NSRSEuclideanInverseDifferential.fderiv_derivativeRangeResidual_comp_fderiv_localInverse_comp_inl_eq_id
#print axioms VPSP.P2NSRSEuclideanInverseDifferential.fderiv_derivativeRangeResidual_comp_fderiv_localInverse_comp_inr_eq_zero
#print axioms VPSP.P2NSRSEuclideanInverseDifferential.range_fderiv_localInverse_tangentBlock_eq_frozenResidual_ker
#print axioms VPSP.P2NSRSEuclideanInverseDifferential.range_fderiv_localInverse_tangentBlock_eq_forward_ker_of_kernel_eq
#print axioms VPSP.P2NSRSEuclideanInverseDifferential.fderiv_forward_comp_fderiv_localInverse_tangentBlock_eq_zero_of_kernel_eq
#print axioms VPSP.P2NSRSEuclideanInverseDifferential.fderivLocalInverseTangentEquiv
#print axioms VPSP.P2NSRSEuclideanInverseDifferential.fderivLocalInverseTangentEquiv_apply_coe
#print axioms VPSP.P2NSRSEuclideanInverseDifferential.fderiv_derivativeRangeResidual_comp_projected_normalInverse_eq_id
#print axioms VPSP.P2NSRSEuclideanInverseDifferential.fderiv_projected_normalInverse_eq_intrinsic_normalInverse
#print axioms VPSP.P2NSRSEuclideanInverseDifferential.fderiv_localInverse_eq_normalTangentShear
#print axioms VPSP.P2NSRSEuclideanInverseDifferential.normDet_fderiv_localInverse_eq_normalInverse_mul_tangent
#print axioms VPSP.P2NSRSEuclideanInverseDifferential.normDet_fderiv_localInverse_eq_inv_normalGram_mul_tangent
#print axioms VPSP.P2NSRSEuclideanInverseDifferential.exists_owned_euclideanLocalInverseDifferentialBall
