import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Research.NoiseSelectedRectification.P1FramedNormalTube
import Research.NoiseSelectedRectification.P1OrthogonalSubmersionProductChart
import Research.NoiseSelectedRectification.P1PlanarScalarNormalFrame

/-!
# A local planar fibre germ derived from the residual itself

The planar framed-tube route previously accepted a genuine level-set base as
input.  This module removes that input in the noncritical scalar planar
subcase.  The original residual together with the derivative-determined
orthogonal tangent coordinate is an actual product coordinate.  Its strict
IFT inverse, restricted to the zero-residual slice, gives a local
parametrisation of the original fibre.

This is deliberately a *germ*: its parameter domain is the true IFT target
slice, not a claimed global component parametrisation.  The result does not
construct a global arc-length coordinate, a tubular neighbourhood along a
noncompact component, or a coarea formula.
-/

namespace VPSP.P1PlanarFibreGermFromResidual

open Filter Topology Set
open VPSP.P1PlanarScalarNormalFrame
open VPSP.P1OrthogonalSubmersionProductChart

noncomputable section

/-- The derivative tangent space of a scalar planar residual at one selected
noncritical point. -/
abbrev PlaneKernel (f : Plane → ℝ) (x : Plane) : Type := (fderiv ℝ f x).ker

/-- The literal residual-plus-orthogonal-tangent coordinate used to derive
the fibre germ.  Its first component is the original nonlinear residual. -/
def planeScalarProductCoordinate (f : Plane → ℝ) (x : Plane) :
    Plane → ℝ × PlaneKernel f x :=
  fun z => (f z, orthogonalKernelCoordinate (fderiv ℝ f x) (z - x))

/-- At a noncritical scalar point this product-coordinate derivative is a
continuous linear equivalence.  The proof uses the actual derivative and its
orthogonal kernel splitting, rather than a dimension-only identification. -/
noncomputable def planeScalarProductDerivativeEquiv
    (f : Plane → ℝ) (x : Plane) (hscale : 0 < planeNormalScale f x) :
    Plane ≃L[ℝ] (ℝ × PlaneKernel f x) :=
  ContinuousLinearEquiv.ofBijective
    (orthogonalSubmersionChartDerivative (fderiv ℝ f x))
    (LinearMap.ker_eq_bot_of_injective (by
      intro u v huv
      apply sub_eq_zero.mp
      have hzero : orthogonalSubmersionChartDerivative (fderiv ℝ f x) (u - v) = 0 := by
        calc
          orthogonalSubmersionChartDerivative (fderiv ℝ f x) (u - v) =
              orthogonalSubmersionChartDerivative (fderiv ℝ f x) u -
                orthogonalSubmersionChartDerivative (fderiv ℝ f x) v :=
            map_sub _ u v
          _ = 0 := sub_eq_zero.mpr huv
      have hkernel : u - v ∈ (fderiv ℝ f x).toLinearMap.ker := by
        change (fderiv ℝ f x) (u - v) = 0
        exact congrArg Prod.fst hzero
      have hprojection :
          (fderiv ℝ f x).toLinearMap.ker.orthogonalProjectionOnto (u - v) = 0 := by
        exact congrArg Prod.snd hzero
      have hsubtype : (⟨u - v, hkernel⟩ : PlaneKernel f x) = 0 := by
        rw [← Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
          (⟨u - v, hkernel⟩ : PlaneKernel f x)]
        exact hprojection
      exact congrArg Subtype.val hsubtype))
    (LinearMap.range_eq_top.mpr (by
      intro w
      obtain ⟨v, hv⟩ :=
        (LinearMap.range_eq_top.mp (fderiv_range_eq_top_of_planeNormalFrame f x hscale)) w.1
      obtain ⟨k, hk, n, hn, hv_decomp⟩ :=
        Submodule.exists_add_mem_mem_orthogonal
          (K := (fderiv ℝ f x).toLinearMap.ker) v
      refine ⟨n + (w.2 : Plane), ?_⟩
      rw [map_add]
      have hn_first : (fderiv ℝ f x) n = w.1 := by
        have hk_zero : (fderiv ℝ f x) k = 0 := hk
        calc
          (fderiv ℝ f x) n = 0 + (fderiv ℝ f x) n := by rw [zero_add]
          _ = (fderiv ℝ f x) k + (fderiv ℝ f x) n := by rw [hk_zero]
          _ = (fderiv ℝ f x) (k + n) := (map_add _ k n).symm
          _ = (fderiv ℝ f x) v := by rw [hv_decomp]
          _ = w.1 := hv
      have hn_second :
          (fderiv ℝ f x).toLinearMap.ker.orthogonalProjectionOnto n = 0 := by
        apply (Submodule.orthogonalProjectionOnto_eq_zero_iff).mpr
        exact hn
      have hnormal : orthogonalSubmersionChartDerivative (fderiv ℝ f x) n = (w.1, 0) := by
        apply Prod.ext
        · exact hn_first
        · exact hn_second
      change orthogonalSubmersionChartDerivative (fderiv ℝ f x) n +
          orthogonalSubmersionChartDerivative (fderiv ℝ f x) (w.2 : Plane) = w
      rw [hnormal, orthogonalSubmersionChartDerivative_apply_tangent]
      simp))

theorem coe_planeScalarProductDerivativeEquiv
    (f : Plane → ℝ) (x : Plane) (hscale : 0 < planeNormalScale f x) :
    (planeScalarProductDerivativeEquiv f x hscale).toContinuousLinearMap =
      orthogonalSubmersionChartDerivative (fderiv ℝ f x) := rfl

/-- The residual-plus-tangent coordinate has the displayed strict derivative
at the true base point. -/
theorem hasStrictFDerivAt_planeScalarProductCoordinate
    (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) (x : Plane)
    (hscale : 0 < planeNormalScale f x) :
    HasStrictFDerivAt (planeScalarProductCoordinate f x)
      (planeScalarProductDerivativeEquiv f x hscale).toContinuousLinearMap x := by
  rw [coe_planeScalarProductDerivativeEquiv]
  change HasStrictFDerivAt
    (fun z => (f z, orthogonalKernelCoordinate (fderiv ℝ f x) (z - x)))
    (orthogonalSubmersionChartDerivative (fderiv ℝ f x)) x
  exact hasStrictFDerivAt_orthogonalSubmersionProductCoordinate f hf x

/-- If the residual is `C²`, its literal residual-plus-tangent product
coordinate is `C²` as well.  The tangential coordinate is a fixed continuous
linear map at the selected point, so no differentiability of a chosen frame
is being assumed here. -/
theorem contDiff_planeScalarProductCoordinate
    (f : Plane → ℝ) (hf : ContDiff ℝ 2 f) (x : Plane) :
    ContDiff ℝ 2 (planeScalarProductCoordinate f x) := by
  unfold planeScalarProductCoordinate
  apply hf.prodMk
  exact (orthogonalKernelCoordinate (fderiv ℝ f x)).contDiff.comp
    (contDiff_id.sub contDiff_const)

/-- The strict-IFT chart of the literal planar product coordinate. -/
noncomputable def planeScalarProductLocalChart
    (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) (x : Plane)
    (hscale : 0 < planeNormalScale f x) :
    OpenPartialHomeomorph Plane (ℝ × PlaneKernel f x) :=
  (hasStrictFDerivAt_planeScalarProductCoordinate f hf x hscale).toOpenPartialHomeomorph
    (planeScalarProductCoordinate f x)

/-- The inverse of the product coordinate, written using the strict-IFT
inverse so that its derivative is available without an extra smoothness
assumption. -/
noncomputable def planeScalarProductLocalInverse
    (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) (x : Plane)
    (hscale : 0 < planeNormalScale f x) :
    (ℝ × PlaneKernel f x) → Plane :=
  (hasStrictFDerivAt_planeScalarProductCoordinate f hf x hscale).localInverse
    (planeScalarProductCoordinate f x) (planeScalarProductDerivativeEquiv f x hscale) x

/-- Restrict the strict-IFT inverse to the exact residual level. -/
def planeScalarFibreGerm
    (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) (x : Plane)
    (hscale : 0 < planeNormalScale f x) :
    PlaneKernel f x → Plane :=
  fun t => planeScalarProductLocalInverse f hf x hscale (f x, t)

/-- The actual target slice on which the local fibre germ is certified to
lie in the product-chart target. -/
def planeScalarFibreGermDomain
    (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) (x : Plane)
    (hscale : 0 < planeNormalScale f x) : Set (PlaneKernel f x) :=
  {t | (f x, t) ∈ (planeScalarProductLocalChart f hf x hscale).target}

theorem isOpen_planeScalarFibreGermDomain
    (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) (x : Plane)
    (hscale : 0 < planeNormalScale f x) :
    IsOpen (planeScalarFibreGermDomain f hf x hscale) := by
  unfold planeScalarFibreGermDomain
  exact ((continuous_const.prodMk continuous_id).isOpen_preimage _
    (planeScalarProductLocalChart f hf x hscale).open_target)

theorem zero_mem_planeScalarFibreGermDomain
    (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) (x : Plane)
    (hscale : 0 < planeNormalScale f x) :
    (0 : PlaneKernel f x) ∈ planeScalarFibreGermDomain f hf x hscale := by
  unfold planeScalarFibreGermDomain planeScalarProductLocalChart
  have hstrict := hasStrictFDerivAt_planeScalarProductCoordinate f hf x hscale
  have htarget := hstrict.image_mem_toOpenPartialHomeomorph_target
  change planeScalarProductCoordinate f x x ∈
    (hstrict.toOpenPartialHomeomorph (planeScalarProductCoordinate f x)).target at htarget
  simpa [planeScalarProductCoordinate] using htarget

/-- The inverse slice is based at the original ambient point exactly. -/
theorem planeScalarFibreGerm_zero
    (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) (x : Plane)
    (hscale : 0 < planeNormalScale f x) :
    planeScalarFibreGerm f hf x hscale 0 = x := by
  unfold planeScalarFibreGerm planeScalarProductLocalInverse
  have hstrict := hasStrictFDerivAt_planeScalarProductCoordinate f hf x hscale
  have hbase := hstrict.localInverse_apply_image
  simpa [planeScalarProductCoordinate] using hbase

/-- On its literal IFT target slice the constructed germ is in the original
level fibre.  This is equality for `f`, not for a projected residual. -/
theorem planeScalarFibreGerm_mapsTo_originalFibre
    (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) (x : Plane)
    (hscale : 0 < planeNormalScale f x)
    (t : PlaneKernel f x) (ht : t ∈ planeScalarFibreGermDomain f hf x hscale) :
    f (planeScalarFibreGerm f hf x hscale t) = f x := by
  have hstrict := hasStrictFDerivAt_planeScalarProductCoordinate f hf x hscale
  have htarget : (f x, t) ∈ (planeScalarProductLocalChart f hf x hscale).target := ht
  have hright := (planeScalarProductLocalChart f hf x hscale).right_inv htarget
  have hinverse_eq : planeScalarProductLocalInverse f hf x hscale =
      (planeScalarProductLocalChart f hf x hscale).symm := by
    unfold planeScalarProductLocalInverse planeScalarProductLocalChart
    exact hstrict.localInverse_def
  rw [← hinverse_eq] at hright
  change planeScalarProductCoordinate f x
    (planeScalarProductLocalInverse f hf x hscale (f x, t)) = (f x, t) at hright
  exact congrArg Prod.fst hright

/-- The derivative of the fibre slice is exactly inclusion of the true
derivative kernel.  This is the tangent-normalization demanded by the
rank-selected clean-fibre recognition chain, derived here from the residual
and inverse function theorem rather than assumed as chart data. -/
theorem hasStrictFDerivAt_planeScalarFibreGerm
    (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) (x : Plane)
    (hscale : 0 < planeNormalScale f x) :
    HasStrictFDerivAt (planeScalarFibreGerm f hf x hscale)
      (fderiv ℝ f x).toLinearMap.ker.subtypeL 0 := by
  let e := planeScalarProductDerivativeEquiv f x hscale
  let hstrict := hasStrictFDerivAt_planeScalarProductCoordinate f hf x hscale
  have hinverse : HasStrictFDerivAt (planeScalarProductLocalInverse f hf x hscale)
      e.symm.toContinuousLinearMap (planeScalarProductCoordinate f x x) := by
    simpa [planeScalarProductLocalInverse, e, hstrict] using hstrict.to_localInverse
  have hslice : HasStrictFDerivAt (fun t : PlaneKernel f x => (f x, t))
      (ContinuousLinearMap.inr ℝ ℝ (PlaneKernel f x)) 0 := by
    have hslice0 := (hasStrictFDerivAt_const (f x) (0 : PlaneKernel f x)).prodMk
      (hasStrictFDerivAt_id (𝕜 := ℝ) (0 : PlaneKernel f x))
    have hlinear : (0 : PlaneKernel f x →L[ℝ] ℝ).prod
        (ContinuousLinearMap.id ℝ (PlaneKernel f x)) =
          ContinuousLinearMap.inr ℝ ℝ (PlaneKernel f x) := by
      ext t <;> simp
    rw [hlinear] at hslice0
    exact hslice0
  have hinverse_base : HasStrictFDerivAt (planeScalarProductLocalInverse f hf x hscale)
      e.symm.toContinuousLinearMap (f x, (0 : PlaneKernel f x)) := by
    simpa [planeScalarProductCoordinate] using hinverse
  have hcomp := hinverse_base.comp 0 hslice
  have hlinear : e.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ ℝ (PlaneKernel f x)) =
        (fderiv ℝ f x).toLinearMap.ker.subtypeL := by
    apply ContinuousLinearMap.ext
    intro t
    apply e.injective
    change e (e.symm (0, t)) = e (t : Plane)
    rw [ContinuousLinearEquiv.apply_symm_apply]
    change (0, t) = orthogonalSubmersionChartDerivative (fderiv ℝ f x) (t : Plane)
    exact (orthogonalSubmersionChartDerivative_apply_tangent (fderiv ℝ f x) t).symm
  rw [hlinear] at hcomp
  change HasStrictFDerivAt (fun t : PlaneKernel f x =>
    planeScalarProductLocalInverse f hf x hscale (f x, t))
    (fderiv ℝ f x).toLinearMap.ker.subtypeL 0 at hcomp
  exact hcomp

/-- Extra local regularity of the **same** strict-IFT inverse.  The original
construction only needed `C¹` and hence exported a strict derivative.  Under
the stronger `C²` residual assumption we use the `C^r` inverse theorem to
show that this very inverse is `C²` at the base target; it is not replaced by
a separately postulated smooth parametrisation. -/
theorem contDiffAt_planeScalarProductLocalInverse
    (f : Plane → ℝ) (hf : ContDiff ℝ 2 f) (x : Plane)
    (hscale : 0 < planeNormalScale f x) :
    ContDiffAt ℝ 2
      (planeScalarProductLocalInverse f (hf.of_le (by norm_num)) x hscale)
      (f x, (0 : PlaneKernel f x)) := by
  let hstrict := hasStrictFDerivAt_planeScalarProductCoordinate
    f (hf.of_le (by norm_num)) x hscale
  let chart := hstrict.toOpenPartialHomeomorph (planeScalarProductCoordinate f x)
  have hsource : x ∈ chart.source := hstrict.mem_toOpenPartialHomeomorph_source
  have htarget : planeScalarProductCoordinate f x x ∈ chart.target :=
    hstrict.image_mem_toOpenPartialHomeomorph_target
  have hinverse_base : chart.symm (planeScalarProductCoordinate f x x) = x :=
    chart.left_inv hsource
  have hderiv : HasFDerivAt (chart : Plane → ℝ × PlaneKernel f x)
      (planeScalarProductDerivativeEquiv f x hscale).toContinuousLinearMap
      (chart.symm (planeScalarProductCoordinate f x x)) := by
    rw [hinverse_base]
    change HasFDerivAt (planeScalarProductCoordinate f x)
      (planeScalarProductDerivativeEquiv f x hscale).toContinuousLinearMap x
    exact hstrict.hasFDerivAt
  have hsmooth : ContDiffAt ℝ 2 (chart : Plane → ℝ × PlaneKernel f x)
      (chart.symm (planeScalarProductCoordinate f x x)) := by
    rw [hinverse_base]
    change ContDiffAt ℝ 2 (planeScalarProductCoordinate f x) x
    exact (contDiff_planeScalarProductCoordinate f hf x).contDiffAt
  have hchart_smooth : ContDiffAt ℝ 2 (chart.symm)
      (planeScalarProductCoordinate f x x) :=
    chart.contDiffAt_symm htarget hderiv hsmooth
  have hlocal_inverse :
      planeScalarProductLocalInverse f (hf.of_le (by norm_num)) x hscale = chart.symm := by
    unfold planeScalarProductLocalInverse
    exact hstrict.localInverse_def
  rw [hlocal_inverse]
  simpa [planeScalarProductCoordinate] using hchart_smooth

/-- The fibre germ itself is `C²` at its true tangent origin whenever the
residual is `C²`.  Together with the previously proved exact fibre identity
and kernel derivative, this provides a locally smooth embedded base directly
from the residual in the planar scalar noncritical case.  It remains a germ:
no global component, arc-length, or uniform tube radius is claimed. -/
theorem contDiffAt_planeScalarFibreGerm
    (f : Plane → ℝ) (hf : ContDiff ℝ 2 f) (x : Plane)
    (hscale : 0 < planeNormalScale f x) :
    ContDiffAt ℝ 2
      (planeScalarFibreGerm f (hf.of_le (by norm_num)) x hscale)
      (0 : PlaneKernel f x) := by
  have hinverse := contDiffAt_planeScalarProductLocalInverse f hf x hscale
  have hslice : ContDiffAt ℝ 2
      (fun t : PlaneKernel f x => (f x, t)) (0 : PlaneKernel f x) :=
    (contDiff_const.prodMk contDiff_id).contDiffAt
  have hcomp := hinverse.comp (0 : PlaneKernel f x) hslice
  change ContDiffAt ℝ 2
    (fun t : PlaneKernel f x =>
      planeScalarProductLocalInverse f (hf.of_le (by norm_num)) x hscale (f x, t))
    (0 : PlaneKernel f x)
  exact hcomp

/-- The canonical normal line along the residual-derived fibre germ.  Both
the base and the normal are obtained from `f`; there is no separately supplied
embedded curve or normal field. -/
def planeScalarFibreNormalLineFrame
    (f : Plane → ℝ) (hf : ContDiff ℝ 2 f) (x : Plane)
    (hscale : 0 < planeNormalScale f x) :
    PlaneKernel f x → (ℝ →L[ℝ] Plane) :=
  fun t => (1 : ℝ →L[ℝ] ℝ).smulRight
    (planeNormalFrame f (planeScalarFibreGerm f (hf.of_le (by norm_num)) x hscale t))

/-- The derived normal line is `C¹` at the actual fibre base under a local
noncriticality certificate at that base alone.  In particular, this does not
silently strengthen a clean local statement to a globally noncritical
submersion. -/
theorem contDiffAt_planeScalarFibreNormalLineFrame
    (f : Plane → ℝ) (hf : ContDiff ℝ 2 f) (x : Plane)
    (hscale : 0 < planeNormalScale f x) :
    ContDiffAt ℝ 1 (planeScalarFibreNormalLineFrame f hf x hscale)
      (0 : PlaneKernel f x) := by
  have hnormalAt : ContDiffAt ℝ 1 (planeNormalFrame f) x :=
    contDiffAt_planeNormalFrame f hf x hscale
  have hgerm : ContDiffAt ℝ 1
      (planeScalarFibreGerm f (hf.of_le (by norm_num)) x hscale)
      (0 : PlaneKernel f x) :=
    (contDiffAt_planeScalarFibreGerm f hf x hscale).of_le (by norm_num)
  have hbase : planeScalarFibreGerm f (hf.of_le (by norm_num)) x hscale 0 = x :=
    planeScalarFibreGerm_zero f (hf.of_le (by norm_num)) x hscale
  rw [← hbase] at hnormalAt
  have hnormal := hnormalAt.comp (0 : PlaneKernel f x) hgerm
  change ContDiffAt ℝ 1 (fun t : PlaneKernel f x =>
    (ContinuousLinearMap.smulRightL ℝ ℝ Plane (1 : ℝ →L[ℝ] ℝ))
      (planeNormalFrame f (planeScalarFibreGerm f (hf.of_le (by norm_num)) x hscale t))) 0
  exact (ContinuousLinearMap.smulRightL ℝ ℝ Plane (1 : ℝ →L[ℝ] ℝ)).contDiff.contDiffAt.comp
    (0 : PlaneKernel f x) hnormal

/-- The actual base-plus-normal tube built from the residual-derived fibre
germ and its residual-derived normal line.  This is deliberately a local
coordinate candidate; local injectivity and a Hausdorff/coarea density still
require the separate geometric certificates recorded in O2. -/
def planeScalarFibreNormalTube
    (f : Plane → ℝ) (hf : ContDiff ℝ 2 f) (x : Plane)
    (hscale : 0 < planeNormalScale f x) :
    PlaneKernel f x × ℝ → Plane :=
  VPSP.P1FramedNormalTube.framedNormalTube
    (planeScalarFibreGerm f (hf.of_le (by norm_num)) x hscale)
    (planeScalarFibreNormalLineFrame f hf x hscale)

/-- The zero-normal section of the derived tube is literally the
residual-derived fibre germ, not a linearized or projected surrogate. -/
theorem planeScalarFibreNormalTube_zero_normal
    (f : Plane → ℝ) (hf : ContDiff ℝ 2 f) (x : Plane)
    (hscale : 0 < planeNormalScale f x) (t : PlaneKernel f x) :
    planeScalarFibreNormalTube f hf x hscale (t, (0 : ℝ)) =
      planeScalarFibreGerm f (hf.of_le (by norm_num)) x hscale t := by
  simp [planeScalarFibreNormalTube, VPSP.P1FramedNormalTube.framedNormalTube]

/-- Hence every zero-normal parameter on the true IFT fibre slice remains on
the original nonlinear level set after it is viewed through the tube. -/
theorem planeScalarFibreNormalTube_zero_normal_mapsTo_originalFibre
    (f : Plane → ℝ) (hf : ContDiff ℝ 2 f) (x : Plane)
    (hscale : 0 < planeNormalScale f x) (t : PlaneKernel f x)
    (ht : t ∈ planeScalarFibreGermDomain f (hf.of_le (by norm_num)) x hscale) :
    f (planeScalarFibreNormalTube f hf x hscale (t, (0 : ℝ))) = f x := by
  rw [planeScalarFibreNormalTube_zero_normal f hf x hscale t]
  exact planeScalarFibreGerm_mapsTo_originalFibre
    f (hf.of_le (by norm_num)) x hscale t ht

/-- The local tube is centered at the selected ambient point exactly. -/
theorem planeScalarFibreNormalTube_zero
    (f : Plane → ℝ) (hf : ContDiff ℝ 2 f) (x : Plane)
    (hscale : 0 < planeNormalScale f x) :
    planeScalarFibreNormalTube f hf x hscale
      ((0 : PlaneKernel f x), (0 : ℝ)) = x := by
  rw [planeScalarFibreNormalTube_zero_normal]
  exact planeScalarFibreGerm_zero f (hf.of_le (by norm_num)) x hscale

/-- The local tube candidate has the literal framed product derivative at
zero normal displacement.  The base derivative is the true kernel inclusion;
the normal-frame derivative is retained by the product rule and vanishes only
where it is applied to the literal zero normal coordinate. -/
theorem hasStrictFDerivAt_planeScalarFibreNormalTube_zero
    (f : Plane → ℝ) (hf : ContDiff ℝ 2 f) (x : Plane)
    (hscale : 0 < planeNormalScale f x) :
    HasStrictFDerivAt (planeScalarFibreNormalTube f hf x hscale)
      (VPSP.P1FramedNormalTube.framedNormalTubeDerivative
        (fderiv ℝ f x).toLinearMap.ker.subtypeL
        (planeScalarFibreNormalLineFrame f hf x hscale 0))
      ((0 : PlaneKernel f x), (0 : ℝ)) := by
  have hbase : HasStrictFDerivAt
      (planeScalarFibreGerm f (hf.of_le (by norm_num)) x hscale)
      (fderiv ℝ f x).toLinearMap.ker.subtypeL
      (0 : PlaneKernel f x) :=
    hasStrictFDerivAt_planeScalarFibreGerm f (hf.of_le (by norm_num)) x hscale
  have hframe : HasStrictFDerivAt (planeScalarFibreNormalLineFrame f hf x hscale)
      (fderiv ℝ (planeScalarFibreNormalLineFrame f hf x hscale) 0)
      (0 : PlaneKernel f x) :=
    (contDiffAt_planeScalarFibreNormalLineFrame f hf x hscale).hasStrictFDerivAt one_ne_zero
  exact VPSP.P1FramedNormalTube.hasStrictFDerivAt_framedNormalTube_zero
    (planeScalarFibreGerm f (hf.of_le (by norm_num)) x hscale)
    (planeScalarFibreNormalLineFrame f hf x hscale) 0
    (fderiv ℝ f x).toLinearMap.ker.subtypeL
    (fderiv ℝ (planeScalarFibreNormalLineFrame f hf x hscale) 0)
    hbase hframe

/-- At the germ origin, the derived normal-line field is literally the
canonical normal line at the original residual point. -/
theorem planeScalarFibreNormalLineFrame_zero
    (f : Plane → ℝ) (hf : ContDiff ℝ 2 f) (x : Plane)
    (hscale : 0 < planeNormalScale f x) :
    planeScalarFibreNormalLineFrame f hf x hscale 0 =
      (1 : ℝ →L[ℝ] ℝ).smulRight (planeNormalFrame f x) := by
  unfold planeScalarFibreNormalLineFrame
  rw [planeScalarFibreGerm_zero f (hf.of_le (by norm_num)) x hscale]

/-- The coordinate swap and positive normal rescaling that identifies a
kernel-coordinate plus scalar normal coordinate with the residual-first
product coordinate.  The factor is the actual normal singular scale, not an
arbitrary basis normalization. -/
def planeFibreTangentNormalCoordinateMap
    (f : Plane → ℝ) (x : Plane) :
    PlaneKernel f x × ℝ →L[ℝ] ℝ × PlaneKernel f x :=
  ((planeNormalScale f x) • (ContinuousLinearMap.snd ℝ (PlaneKernel f x) ℝ)).prod
    (ContinuousLinearMap.fst ℝ (PlaneKernel f x) ℝ)

@[simp] theorem planeFibreTangentNormalCoordinateMap_apply
    (f : Plane → ℝ) (x : Plane) (p : PlaneKernel f x × ℝ) :
    planeFibreTangentNormalCoordinateMap f x p =
      (planeNormalScale f x * p.2, p.1) := by
  simp [planeFibreTangentNormalCoordinateMap, smul_eq_mul]

/-- Positivity of the normal scale gives a genuine continuous linear
equivalence between tangent-plus-normal coordinates and the residual-first
IFT coordinates. -/
noncomputable def planeFibreTangentNormalCoordinateEquiv
    (f : Plane → ℝ) (x : Plane) (hscale : 0 < planeNormalScale f x) :
    (PlaneKernel f x × ℝ) ≃L[ℝ] (ℝ × PlaneKernel f x) :=
  ContinuousLinearEquiv.ofBijective (planeFibreTangentNormalCoordinateMap f x)
    (LinearMap.ker_eq_bot_of_injective (by
      intro p q hpq
      have hnormal := congrArg Prod.fst hpq
      have htangent := congrArg Prod.snd hpq
      change planeNormalScale f x * p.2 = planeNormalScale f x * q.2 at hnormal
      change p.1 = q.1 at htangent
      apply Prod.ext htangent
      nlinarith))
    (LinearMap.range_eq_top.mpr (by
      intro w
      refine ⟨(w.2, w.1 / planeNormalScale f x), ?_⟩
      apply Prod.ext
      · change planeNormalScale f x * (w.1 / planeNormalScale f x) = w.1
        field_simp [ne_of_gt hscale]
      · rfl))

theorem coe_planeFibreTangentNormalCoordinateEquiv
    (f : Plane → ℝ) (x : Plane) (hscale : 0 < planeNormalScale f x) :
    (planeFibreTangentNormalCoordinateEquiv f x hscale).toContinuousLinearMap =
      planeFibreTangentNormalCoordinateMap f x := rfl

/-- The fully derived tangent-plus-normal derivative equivalence for the
residual-generated tube.  It is built from the actual product-coordinate IFT
equivalence and the actual normal scale. -/
noncomputable def planeScalarFibreNormalTubeDerivativeEquiv
    (f : Plane → ℝ) (x : Plane) (hscale : 0 < planeNormalScale f x) :
    (PlaneKernel f x × ℝ) ≃L[ℝ] Plane :=
  (planeFibreTangentNormalCoordinateEquiv f x hscale).trans
    (planeScalarProductDerivativeEquiv f x hscale).symm

/-- The canonical normal is genuinely orthogonal to the true derivative
kernel. This is the missing linear fact needed to identify the tube
derivative, proved from the Riesz adjoint rather than by choosing a
complement. -/
theorem planeNormalFrame_mem_kernel_orthogonal
    (f : Plane → ℝ) (x : Plane) :
    planeNormalFrame f x ∈ (fderiv ℝ f x).toLinearMap.kerᗮ := by
  rw [Submodule.mem_orthogonal]
  intro k hk
  have hkernel : (fderiv ℝ f x) k = 0 := hk
  have hadjoint := (fderiv ℝ f x).adjoint_inner_right k (1 : ℝ)
  have hgradient : @inner ℝ Plane _ k (planeGradient f x) = 0 := by
    change @inner ℝ Plane _ k ((fderiv ℝ f x).adjoint (1 : ℝ)) = 0
    simpa [hkernel] using hadjoint
  unfold planeNormalFrame
  rw [real_inner_smul_right, hgradient, mul_zero]

/-- The derived IFT equivalence is exactly the derivative of the actual
residual-generated base-plus-normal tube. No abstract equivalence, tangent
column, or normal column survives as a separate caller-supplied hypothesis in
this planar scalar noncritical subcase. -/
theorem coe_planeScalarFibreNormalTubeDerivativeEquiv
    (f : Plane → ℝ) (hf : ContDiff ℝ 2 f) (x : Plane)
    (hscale : 0 < planeNormalScale f x) :
    (planeScalarFibreNormalTubeDerivativeEquiv f x hscale).toContinuousLinearMap =
      VPSP.P1FramedNormalTube.framedNormalTubeDerivative
        (fderiv ℝ f x).toLinearMap.ker.subtypeL
        (planeScalarFibreNormalLineFrame f hf x hscale 0) := by
  let e := planeScalarProductDerivativeEquiv f x hscale
  apply ContinuousLinearMap.ext
  rintro ⟨t, r⟩
  apply e.injective
  change e (e.symm (planeFibreTangentNormalCoordinateMap f x (t, r))) =
    e (VPSP.P1FramedNormalTube.framedNormalTubeDerivative
      (fderiv ℝ f x).toLinearMap.ker.subtypeL
      (planeScalarFibreNormalLineFrame f hf x hscale 0) (t, r))
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change planeFibreTangentNormalCoordinateMap f x (t, r) =
    e ((t : Plane) + planeScalarFibreNormalLineFrame f hf x hscale 0 r)
  have htangent : e (t : Plane) = (0, t) := by
    exact orthogonalSubmersionChartDerivative_apply_tangent (fderiv ℝ f x) t
  have hnormal : e (planeNormalFrame f x) = (planeNormalScale f x, 0) := by
    apply Prod.ext
    · exact fderiv_apply_planeNormalFrame f x hscale
    · exact (Submodule.orthogonalProjectionOnto_eq_zero_iff).mpr
        (planeNormalFrame_mem_kernel_orthogonal f x)
  rw [planeScalarFibreNormalLineFrame_zero f hf x hscale]
  change planeFibreTangentNormalCoordinateMap f x (t, r) =
    e ((t : Plane) + r • planeNormalFrame f x)
  rw [map_add, htangent, map_smul, hnormal]
  apply Prod.ext
  · simp [planeFibreTangentNormalCoordinateMap_apply, smul_eq_mul, mul_comm]
  · simp [planeFibreTangentNormalCoordinateMap_apply]

/-- The residual-generated planar normal tube has an invertible strict
derivative at its actual fibre base.  This is the completed local
`residual → original fibre → canonical normal tube → strict IFT` chain.  It
is still a local result and makes no global tube, arc-length, Jacobian-one,
Hausdorff, coarea, or posterior-law claim. -/
theorem hasStrictFDerivAt_planeScalarFibreNormalTube_zero_of_equiv
    (f : Plane → ℝ) (hf : ContDiff ℝ 2 f) (x : Plane)
    (hscale : 0 < planeNormalScale f x) :
    HasStrictFDerivAt (planeScalarFibreNormalTube f hf x hscale)
      (planeScalarFibreNormalTubeDerivativeEquiv f x hscale).toContinuousLinearMap
      ((0 : PlaneKernel f x), (0 : ℝ)) := by
  rw [coe_planeScalarFibreNormalTubeDerivativeEquiv f hf x hscale]
  exact hasStrictFDerivAt_planeScalarFibreNormalTube_zero f hf x hscale

/-- The actual strict-IFT partial homeomorphism for the residual-generated
planar normal tube.  Its source is produced by the inverse-function theorem,
not replaced by an asserted numerical radius. -/
noncomputable def planeScalarFibreNormalTubeLocalChart
  (f : Plane → ℝ) (hf : ContDiff ℝ 2 f) (x : Plane)
    (hscale : 0 < planeNormalScale f x) :
    OpenPartialHomeomorph (PlaneKernel f x × ℝ) Plane :=
  HasStrictFDerivAt.toOpenPartialHomeomorph
    (planeScalarFibreNormalTube f hf x hscale)
    (hasStrictFDerivAt_planeScalarFibreNormalTube_zero_of_equiv f hf x hscale)

/-- The local tube chart contains its literal zero tangent/zero normal base
coordinate. -/
theorem zero_mem_planeScalarFibreNormalTubeLocalChart_source
    (f : Plane → ℝ) (hf : ContDiff ℝ 2 f) (x : Plane)
    (hscale : 0 < planeNormalScale f x) :
    ((0 : PlaneKernel f x), (0 : ℝ)) ∈
      (planeScalarFibreNormalTubeLocalChart f hf x hscale).source := by
  unfold planeScalarFibreNormalTubeLocalChart
  exact HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source
    (hasStrictFDerivAt_planeScalarFibreNormalTube_zero_of_equiv f hf x hscale)

/-- The generated local chart has the genuine IFT left-inverse germ.  This is
the strongest injectivity claim made here; it is intentionally not promoted
to a global injective tube or a uniform tubular radius. -/
theorem eventually_planeScalarFibreNormalTubeLocalChart_left_inverse
    (f : Plane → ℝ) (hf : ContDiff ℝ 2 f) (x : Plane)
    (hscale : 0 < planeNormalScale f x) :
    ∀ᶠ p in 𝓝 ((0 : PlaneKernel f x), (0 : ℝ)),
      (planeScalarFibreNormalTubeLocalChart f hf x hscale).symm
        (planeScalarFibreNormalTube f hf x hscale p) = p := by
  have hstrict := hasStrictFDerivAt_planeScalarFibreNormalTube_zero_of_equiv
    f hf x hscale
  change ∀ᶠ p in 𝓝 ((0 : PlaneKernel f x), (0 : ℝ)),
    HasStrictFDerivAt.localInverse (planeScalarFibreNormalTube f hf x hscale)
      (planeScalarFibreNormalTubeDerivativeEquiv f x hscale)
      ((0 : PlaneKernel f x), (0 : ℝ)) hstrict
      (planeScalarFibreNormalTube f hf x hscale p) = p
  exact hstrict.eventually_left_inverse

end

end VPSP.P1PlanarFibreGermFromResidual

#print axioms VPSP.P1PlanarFibreGermFromResidual.planeScalarProductDerivativeEquiv
#print axioms VPSP.P1PlanarFibreGermFromResidual.hasStrictFDerivAt_planeScalarProductCoordinate
#print axioms VPSP.P1PlanarFibreGermFromResidual.planeScalarFibreGerm_mapsTo_originalFibre
#print axioms VPSP.P1PlanarFibreGermFromResidual.hasStrictFDerivAt_planeScalarFibreGerm
#print axioms VPSP.P1PlanarFibreGermFromResidual.contDiffAt_planeScalarProductLocalInverse
#print axioms VPSP.P1PlanarFibreGermFromResidual.contDiffAt_planeScalarFibreGerm
#print axioms VPSP.P1PlanarFibreGermFromResidual.contDiffAt_planeScalarFibreNormalLineFrame
#print axioms VPSP.P1PlanarFibreGermFromResidual.planeScalarFibreNormalTube_zero_normal_mapsTo_originalFibre
#print axioms VPSP.P1PlanarFibreGermFromResidual.hasStrictFDerivAt_planeScalarFibreNormalTube_zero
#print axioms VPSP.P1PlanarFibreGermFromResidual.planeNormalFrame_mem_kernel_orthogonal
#print axioms VPSP.P1PlanarFibreGermFromResidual.coe_planeScalarFibreNormalTubeDerivativeEquiv
#print axioms VPSP.P1PlanarFibreGermFromResidual.hasStrictFDerivAt_planeScalarFibreNormalTube_zero_of_equiv
#print axioms VPSP.P1PlanarFibreGermFromResidual.zero_mem_planeScalarFibreNormalTubeLocalChart_source
#print axioms VPSP.P1PlanarFibreGermFromResidual.eventually_planeScalarFibreNormalTubeLocalChart_left_inverse
