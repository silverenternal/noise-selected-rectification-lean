import Research.NoiseSelectedRectification.P1FiniteDimensionalTubeJacobian
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Local tubes from a differentiable framed embedded base

This file isolates one genuine local step in the P1 geometry route.  A
smooth clean fibre is often described by a base parametrisation and a normal
frame.  The required tube map is not merely notation: at zero normal
displacement its derivative must be the tangent derivative plus the *actual*
normal-frame block.  The theorem below derives that derivative directly from
Fréchet differentiability of the base and frame.  It neither assumes a
coarea formula nor claims that an arbitrary clean fibre supplies the base or
frame.

The later local inverse/COV result consumes an explicit bijectivity proof for
this derivative.  This separation is deliberate: orthonormality or a
Hausdorff normalisation controls that proof in a concrete geometry, whereas
the product-rule result here is valid for every differentiable frame.
-/

namespace VPSP.P1FramedNormalTube

open Filter Topology Set

noncomputable section

variable {T N E : Type*}
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The base-plus-normal coordinate map associated with a parametrised base
and a (not necessarily constant) linear normal frame. -/
def framedNormalTube (base : T → E) (frame : T → N →L[ℝ] E) : T × N → E :=
  fun p => base p.1 + frame p.1 p.2

/-- Its zero-normal differential: tangent changes use `baseDerivative`, while
normal changes use the actual frame at the base point. -/
def framedNormalTubeDerivative
    (baseDerivative : T →L[ℝ] E) (frameAtBase : N →L[ℝ] E) :
    T × N →L[ℝ] E :=
  baseDerivative.comp (ContinuousLinearMap.fst ℝ T N) +
    frameAtBase.comp (ContinuousLinearMap.snd ℝ T N)

/-- A `C¹` embedded base and `C¹` normal frame give a `C¹` tube map before
any inverse or density claim is made. This is the differentiability input for
the local product rule below, not a surrogate for a smooth normal bundle
constructed from an arbitrary clean fibre. -/
theorem contDiff_framedNormalTube
    (base : T → E) (frame : T → N →L[ℝ] E)
    (hbase : ContDiff ℝ 1 base) (hframe : ContDiff ℝ 1 frame) :
    ContDiff ℝ 1 (framedNormalTube base frame) := by
  unfold framedNormalTube
  exact (hbase.comp contDiff_fst).add ((hframe.comp contDiff_fst).clm_apply contDiff_snd)

/-- At a zero normal coordinate, the derivative of a varying frame has no
extra term: the derivative of the frame is applied to the zero normal vector.
This is the local product-rule fact that turns a differentiable framed base
into an honest tube coordinate candidate. -/
theorem hasFDerivAt_framedNormalTube_zero
    (base : T → E) (frame : T → N →L[ℝ] E)
    (u : T) (baseDerivative : T →L[ℝ] E)
    (frameDerivative : T →L[ℝ] (N →L[ℝ] E))
    (hbase : HasFDerivAt base baseDerivative u)
    (hframe : HasFDerivAt frame frameDerivative u) :
    HasFDerivAt (framedNormalTube base frame)
      (framedNormalTubeDerivative baseDerivative (frame u)) (u, (0 : N)) := by
  change HasFDerivAt (fun p : T × N => base p.1 + frame p.1 p.2)
    (baseDerivative.comp (ContinuousLinearMap.fst ℝ T N) +
      (frame u).comp (ContinuousLinearMap.snd ℝ T N)) (u, (0 : N))
  have hbase_lift : HasFDerivAt (fun p : T × N => base p.1)
      (baseDerivative.comp (ContinuousLinearMap.fst ℝ T N)) (u, (0 : N)) := by
    exact hbase.comp (u, (0 : N)) hasFDerivAt_fst
  have hframe_lift : HasFDerivAt (fun p : T × N => frame p.1)
      (frameDerivative.comp (ContinuousLinearMap.fst ℝ T N)) (u, (0 : N)) := by
    exact hframe.comp (u, (0 : N)) hasFDerivAt_fst
  have happly : HasFDerivAt (fun p : T × N => frame p.1 p.2)
      (((frame u).comp (ContinuousLinearMap.snd ℝ T N)) +
        (frameDerivative.comp (ContinuousLinearMap.fst ℝ T N)).flip (0 : N))
      (u, (0 : N)) := by
    exact hframe_lift.clm_apply hasFDerivAt_snd
  have happly_simplified : HasFDerivAt (fun p : T × N => frame p.1 p.2)
      ((frame u).comp (ContinuousLinearMap.snd ℝ T N)) (u, (0 : N)) := by
    simpa using happly
  exact hbase_lift.add happly_simplified

/-- Strict differentiability has the same zero-normal product rule.  This is
the form needed by the inverse function theorem; the normal-frame derivative
still vanishes at zero normal displacement rather than being discarded by an
assumption. -/
theorem hasStrictFDerivAt_framedNormalTube_zero
    (base : T → E) (frame : T → N →L[ℝ] E)
    (u : T) (baseDerivative : T →L[ℝ] E)
    (frameDerivative : T →L[ℝ] (N →L[ℝ] E))
    (hbase : HasStrictFDerivAt base baseDerivative u)
    (hframe : HasStrictFDerivAt frame frameDerivative u) :
    HasStrictFDerivAt (framedNormalTube base frame)
      (framedNormalTubeDerivative baseDerivative (frame u)) (u, (0 : N)) := by
  change HasStrictFDerivAt (fun p : T × N => base p.1 + frame p.1 p.2)
    (baseDerivative.comp (ContinuousLinearMap.fst ℝ T N) +
      (frame u).comp (ContinuousLinearMap.snd ℝ T N)) (u, (0 : N))
  have hbase_lift : HasStrictFDerivAt (fun p : T × N => base p.1)
      (baseDerivative.comp (ContinuousLinearMap.fst ℝ T N)) (u, (0 : N)) := by
    exact hbase.comp (u, (0 : N)) hasStrictFDerivAt_fst
  have hframe_lift : HasStrictFDerivAt (fun p : T × N => frame p.1)
      (frameDerivative.comp (ContinuousLinearMap.fst ℝ T N)) (u, (0 : N)) := by
    exact hframe.comp (u, (0 : N)) hasStrictFDerivAt_fst
  have happly : HasStrictFDerivAt (fun p : T × N => frame p.1 p.2)
      (((frame u).comp (ContinuousLinearMap.snd ℝ T N)) +
        (frameDerivative.comp (ContinuousLinearMap.fst ℝ T N)).flip (0 : N))
      (u, (0 : N)) := by
    exact hframe_lift.clm_apply hasStrictFDerivAt_snd
  have happly_simplified : HasStrictFDerivAt (fun p : T × N => frame p.1 p.2)
      ((frame u).comp (ContinuousLinearMap.snd ℝ T N)) (u, (0 : N)) := by
    simpa using happly
  exact hbase_lift.add happly_simplified

/-- The `C¹` version has no caller-supplied derivative fields.  It derives the
strict zero-normal tube derivative from the true Fréchet derivatives of the
base and frame, so a smooth geometric application can expose exactly the
object required by strict IFT. -/
theorem hasStrictFDerivAt_framedNormalTube_zero_of_contDiff
    (base : T → E) (frame : T → N →L[ℝ] E) (u : T)
    (hbase : ContDiff ℝ 1 base) (hframe : ContDiff ℝ 1 frame) :
    HasStrictFDerivAt (framedNormalTube base frame)
      (framedNormalTubeDerivative (fderiv ℝ base u) (frame u)) (u, (0 : N)) := by
  have hbase_deriv : HasFDerivAt base (fderiv ℝ base u) u :=
    (hbase.differentiable one_ne_zero u).hasFDerivAt
  have hframe_deriv : HasFDerivAt frame (fderiv ℝ frame u) u :=
    (hframe.differentiable one_ne_zero u).hasFDerivAt
  have hderiv := hasFDerivAt_framedNormalTube_zero
    base frame u (fderiv ℝ base u) (fderiv ℝ frame u) hbase_deriv hframe_deriv
  exact (contDiff_framedNormalTube base frame hbase hframe).contDiffAt.hasStrictFDerivAt'
    hderiv one_ne_zero

/-- Re-express the product-rule derivative as the supplied geometric
equivalence.  Keeping this conversion separate makes the determinant or
orthonormal-frame calculation a visible proof obligation at every use. -/
theorem hasStrictFDerivAt_framedNormalTube_zero_of_equiv
    (base : T → E) (frame : T → N →L[ℝ] E)
    (u : T) (baseDerivative : T →L[ℝ] E)
    (frameDerivative : T →L[ℝ] (N →L[ℝ] E))
    (hbase : HasStrictFDerivAt base baseDerivative u)
    (hframe : HasStrictFDerivAt frame frameDerivative u)
    (derivativeEquiv : (T × N) ≃L[ℝ] E)
    (hderivative : derivativeEquiv.toContinuousLinearMap =
      framedNormalTubeDerivative baseDerivative (frame u)) :
    HasStrictFDerivAt (framedNormalTube base frame)
      derivativeEquiv.toContinuousLinearMap (u, (0 : N)) := by
  rw [hderivative]
  exact hasStrictFDerivAt_framedNormalTube_zero
    base frame u baseDerivative frameDerivative hbase hframe

variable [CompleteSpace T] [CompleteSpace N]

/-- The actual strict-IFT inverse of a framed normal tube.  An equivalence is
required as concrete input because `C¹` regularity alone does not prevent a
folded tube.  Its equality with the product-rule derivative is explicit and
therefore auditable in a geometric application. -/
noncomputable def framedNormalTubeLocalInverse
    (base : T → E) (frame : T → N →L[ℝ] E)
    (u : T) (baseDerivative : T →L[ℝ] E)
    (frameDerivative : T →L[ℝ] (N →L[ℝ] E))
    (hbase : HasStrictFDerivAt base baseDerivative u)
    (hframe : HasStrictFDerivAt frame frameDerivative u)
    (derivativeEquiv : (T × N) ≃L[ℝ] E)
    (hderivative : derivativeEquiv.toContinuousLinearMap =
      framedNormalTubeDerivative baseDerivative (frame u)) : E → T × N :=
  (hasStrictFDerivAt_framedNormalTube_zero_of_equiv
    base frame u baseDerivative frameDerivative hbase hframe derivativeEquiv hderivative).localInverse
      (framedNormalTube base frame) derivativeEquiv (u, (0 : N))

/-- The local inverse is a left inverse near the base coordinate.  This is a
germ statement, deliberately weaker than a global tube claim. -/
theorem framedNormalTubeLocalInverse_eventually_left_inverse
    (base : T → E) (frame : T → N →L[ℝ] E)
    (u : T) (baseDerivative : T →L[ℝ] E)
    (frameDerivative : T →L[ℝ] (N →L[ℝ] E))
    (hbase : HasStrictFDerivAt base baseDerivative u)
    (hframe : HasStrictFDerivAt frame frameDerivative u)
    (derivativeEquiv : (T × N) ≃L[ℝ] E)
    (hderivative : derivativeEquiv.toContinuousLinearMap =
      framedNormalTubeDerivative baseDerivative (frame u)) :
    ∀ᶠ p in 𝓝 (u, (0 : N)),
      framedNormalTubeLocalInverse base frame u baseDerivative frameDerivative
        hbase hframe derivativeEquiv hderivative (framedNormalTube base frame p) = p := by
  have hstrict := hasStrictFDerivAt_framedNormalTube_zero_of_equiv
    base frame u baseDerivative frameDerivative hbase hframe derivativeEquiv hderivative
  simpa [framedNormalTubeLocalInverse, hderivative] using
    hstrict.eventually_left_inverse

/-- At the base, the IFT inverse returns the zero normal coordinate exactly. -/
theorem framedNormalTubeLocalInverse_apply_base
    (base : T → E) (frame : T → N →L[ℝ] E)
    (u : T) (baseDerivative : T →L[ℝ] E)
    (frameDerivative : T →L[ℝ] (N →L[ℝ] E))
    (hbase : HasStrictFDerivAt base baseDerivative u)
    (hframe : HasStrictFDerivAt frame frameDerivative u)
    (derivativeEquiv : (T × N) ≃L[ℝ] E)
    (hderivative : derivativeEquiv.toContinuousLinearMap =
      framedNormalTubeDerivative baseDerivative (frame u)) :
    framedNormalTubeLocalInverse base frame u baseDerivative frameDerivative
      hbase hframe derivativeEquiv hderivative (base u) = (u, (0 : N)) := by
  have hstrict := hasStrictFDerivAt_framedNormalTube_zero_of_equiv
    base frame u baseDerivative frameDerivative hbase hframe derivativeEquiv hderivative
  simpa [framedNormalTubeLocalInverse, hderivative, framedNormalTube] using
    hstrict.localInverse_apply_image

end

end VPSP.P1FramedNormalTube

#print axioms VPSP.P1FramedNormalTube.hasFDerivAt_framedNormalTube_zero
#print axioms VPSP.P1FramedNormalTube.contDiff_framedNormalTube
#print axioms VPSP.P1FramedNormalTube.hasStrictFDerivAt_framedNormalTube_zero
#print axioms VPSP.P1FramedNormalTube.hasStrictFDerivAt_framedNormalTube_zero_of_contDiff
#print axioms VPSP.P1FramedNormalTube.hasStrictFDerivAt_framedNormalTube_zero_of_equiv
#print axioms VPSP.P1FramedNormalTube.framedNormalTubeLocalInverse_eventually_left_inverse
#print axioms VPSP.P1FramedNormalTube.framedNormalTubeLocalInverse_apply_base
