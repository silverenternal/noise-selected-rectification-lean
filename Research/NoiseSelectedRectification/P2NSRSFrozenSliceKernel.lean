import Research.NoiseSelectedRectification.P2NSRSFixedLevelSlice

/-!
# Tangential derivative annihilation on an owned frozen residual slice

This is the first kernel-checked A4 rank-stability atom.  A rank-selected
chart freezes a projected residual at a cell centre.  On an actually owned
fixed slice, however, the inverse slice maps a neighbourhood into the
*literal* original target fibre.  Differentiating that equality shows that
the true derivative kills every slice-tangent derivative.  It is not a
coarea formula and does not yet identify the full tangent kernel or compare
the frozen normal Gram with the intrinsic one.
-/

namespace VPSP.P2NSRSFrozenSliceKernel

open Filter Set Topology
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P1RankSelectedInverseTubeDifferential
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1RankSelectedProductChartRegularity
open VPSP.P1RankSelectedProductCoV
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSFixedLevelSlice
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSInverseProductOwnership

noncomputable section

/-- The differential form of the elementary local principle used below.  If
`F ∘ tau` is locally a constant, then the true derivative kills the tangent
block of `tau`.  Keeping this statement independent of a chart prevents a
fixed projected residual from being confused with the original residual. -/
theorem fderiv_comp_eq_zero_of_eventuallyEq_const
    {E A B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (F : A → B) (tau : E → A) (u : E) (b : B)
    (hforward : HasFDerivAt F (fderiv ℝ F (tau u)) (tau u))
    (htangent : HasFDerivAt tau (fderiv ℝ tau u) u)
    (hvalue : (fun v => F (tau v)) =ᶠ[𝓝 u] fun _ => b) :
    (fderiv ℝ F (tau u)).toLinearMap.comp (fderiv ℝ tau u).toLinearMap = 0 := by
  have hcomp : HasFDerivAt (fun v => F (tau v))
      ((fderiv ℝ F (tau u)).comp (fderiv ℝ tau u)) u := by
    exact hforward.comp u htangent
  have hconst : HasFDerivAt (𝕜 := ℝ) (fun _ : E => b) (0 : E →L[ℝ] B) u := by
    exact hasFDerivAt_const (𝕜 := ℝ) (E := E) (F := B) b u
  have hzero : HasFDerivAt (𝕜 := ℝ) (fun v => F (tau v)) (0 : E →L[ℝ] B) u := by
    exact hconst.congr_of_eventuallyEq hvalue
  have hderiv : (fderiv ℝ F (tau u)).comp (fderiv ℝ tau u) = 0 :=
    hcomp.unique hzero
  apply LinearMap.ext
  intro v
  have happly := congrArg (fun L : E →L[ℝ] B => L v) hderiv
  simpa using happly

/-- A companion inverse-chart calculus atom.  It turns an actual local
right-inverse relation into the derivative identity needed to identify the
frozen residual kernel.  It is stated independently of NSR-S so that the
later rank argument has no hidden geometric premise. -/
theorem fderiv_comp_eq_id_of_eventuallyEq_id
    {E A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (G : A → E) (H : E → A) (u : E)
    (hforward : HasFDerivAt G (fderiv ℝ G (H u)) (H u))
    (hinverse : HasFDerivAt H (fderiv ℝ H u) u)
    (hvalue : (fun v => G (H v)) =ᶠ[𝓝 u] id) :
    (fderiv ℝ G (H u)).toLinearMap.comp (fderiv ℝ H u).toLinearMap =
      LinearMap.id := by
  have hcomp : HasFDerivAt (fun v => G (H v))
      ((fderiv ℝ G (H u)).comp (fderiv ℝ H u)) u := by
    exact hforward.comp u hinverse
  have hid : HasFDerivAt (id : E → E) (ContinuousLinearMap.id ℝ E) u :=
    hasFDerivAt_id u
  have hsame : HasFDerivAt (fun v => G (H v)) (ContinuousLinearMap.id ℝ E) u := by
    exact hid.congr_of_eventuallyEq hvalue
  have hderiv : (fderiv ℝ G (H u)).comp (fderiv ℝ H u) =
      ContinuousLinearMap.id ℝ E := hcomp.unique hsame
  exact congrArg ContinuousLinearMap.toLinearMap hderiv

/-- Differentiating a fixed-first-coordinate restriction of a product chart
selects exactly the pure tangent block of the inverse derivative.  This is
the algebraic bridge between the chart inverse identities and an owned
fixed-level slice. -/
theorem hasFDerivAt_fixedFst_slice
    {A K E : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : A × K → E) (a : A) (u : K)
    (hH : HasFDerivAt H (fderiv ℝ H (a, u)) (a, u)) :
    HasFDerivAt (fun v => H (a, v))
      ((fderiv ℝ H (a, u)).comp (ContinuousLinearMap.inr ℝ A K)) u := by
  have hinsertion : HasFDerivAt (fun v : K => (a, v))
      (ContinuousLinearMap.inr ℝ A K) u := by
    exact (hasFDerivAt_const (𝕜 := ℝ) (E := K) (F := A) a u).prodMk
      (hasFDerivAt_id u)
  exact hH.comp u hinsertion

/-- Pointwise derivative formula for the fixed-first-coordinate restriction.
It is deliberately expressed through `inr`, so it cannot silently acquire a
normal coordinate contribution. -/
theorem fderiv_fixedFst_slice_eq_pure_tangent_block
    {A K E : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : A × K → E) (a : A) (u : K)
  (hH : HasFDerivAt H (fderiv ℝ H (a, u)) (a, u)) :
    fderiv ℝ (fun v => H (a, v)) u =
      (fderiv ℝ H (a, u)).comp (ContinuousLinearMap.inr ℝ A K) :=
  (hasFDerivAt_fixedFst_slice H a u hH).fderiv

/-- Linear-algebraic kernel upgrade for a locally invertible product chart.
If the first coordinate derivative kills `w`, the inverse differential writes
`w` as a pure tangent block.  Any true residual derivative which annihilates
that block must therefore annihilate `w`.  This isolates the exact
finite-dimensional implication needed to promote slice tangency to the
frozen-kernel inclusion. -/
theorem apply_eq_zero_of_inverseProduct_tangent_kernel
    {A K E X : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (DG : E →L[ℝ] (A × K)) (DH : (A × K) →L[ℝ] E) (DF : E →L[ℝ] X)
    (hleft : DH.comp DG = ContinuousLinearMap.id ℝ E)
    (hpure : ∀ k : K, DF (DH (0, k)) = 0)
    (w : E) (hw : (DG w).1 = 0) :
    DF w = 0 := by
  have hcoords : DG w = (0, (DG w).2) := Prod.ext hw rfl
  have hleft_apply := congrArg (fun L : E →L[ℝ] E => L w) hleft
  have hleft_apply' : DH (DG w) = w := by
    simpa using hleft_apply
  calc
    DF w = DF (DH (DG w)) := by rw [hleft_apply']
    _ = DF (DH (0, (DG w).2)) := by rw [hcoords]
    _ = 0 := hpure (DG w).2

/-- The true residual annihilates the pure tangent block of an inverse
product chart whenever the corresponding fixed-level slice is locally a
literal fibre.  This is the analytic input for
`apply_eq_zero_of_inverseProduct_tangent_kernel`. -/
theorem forward_apply_inverse_pure_tangent_eq_zero_of_eventuallyEq_const
    {A K E X : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : E → X) (H : A × K → E) (a : A) (u : K) (c : X)
    (hforward : HasFDerivAt F (fderiv ℝ F (H (a, u))) (H (a, u)))
    (hH : HasFDerivAt H (fderiv ℝ H (a, u)) (a, u))
    (hvalue : (fun v => F (H (a, v))) =ᶠ[𝓝 u] fun _ => c)
    (k : K) :
    fderiv ℝ F (H (a, u)) (fderiv ℝ H (a, u) (0, k)) = 0 := by
  let tau : K → E := fun v => H (a, v)
  have hslice : HasFDerivAt tau
      ((fderiv ℝ H (a, u)).comp (ContinuousLinearMap.inr ℝ A K)) u :=
    hasFDerivAt_fixedFst_slice H a u hH
  have hftau : fderiv ℝ tau u =
      (fderiv ℝ H (a, u)).comp (ContinuousLinearMap.inr ℝ A K) := hslice.fderiv
  have htangent : HasFDerivAt tau (fderiv ℝ tau u) u := by
    rw [hftau]
    exact hslice
  have hzero := fderiv_comp_eq_zero_of_eventuallyEq_const F tau u c
    hforward htangent hvalue
  have happly := congrArg (fun L : K →ₗ[ℝ] X => L k) hzero
  simpa [tau, hftau] using happly

/-- A complete local frozen-kernel-to-true-kernel implication.  The only
geometric requirements are an inverse differential pair and literal
fixed-level ownership; the first-coordinate condition is left explicit so
the theorem cannot accidentally use a projected residual as though it were
the original forward map. -/
theorem forward_apply_eq_zero_of_frozen_first_derivative_zero
    {A K E X : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : E → X) (G : E → (A × K)) (H : (A × K) → E)
    (a : A) (u : K) (c : X)
    (hforward : HasFDerivAt F (fderiv ℝ F (H (a, u))) (H (a, u)))
    (hH : HasFDerivAt H (fderiv ℝ H (a, u)) (a, u))
    (hleft : (fderiv ℝ H (a, u)).comp (fderiv ℝ G (H (a, u))) =
      ContinuousLinearMap.id ℝ E)
    (hvalue : (fun v => F (H (a, v))) =ᶠ[𝓝 u] fun _ => c)
    (w : E) (hw : (fderiv ℝ G (H (a, u)) w).1 = 0) :
    fderiv ℝ F (H (a, u)) w = 0 := by
  exact apply_eq_zero_of_inverseProduct_tangent_kernel
    (fderiv ℝ G (H (a, u))) (fderiv ℝ H (a, u))
    (fderiv ℝ F (H (a, u))) hleft
    (fun k => forward_apply_inverse_pure_tangent_eq_zero_of_eventuallyEq_const
      F H a u c hforward hH hvalue k)
    w hw

/-- On a point where the actual rank-selected chart inverse is `C¹`, the
derivatives of the chart and its literal inverse compose to the identity.
This exposes the inverse differential relation required for the frozen-kernel
half of J2; it is not yet a statement about the true forward kernel. -/
theorem fderiv_rankSelectedOrthogonalProductChart_comp_fderiv_symm_eq_id
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (target_to_ambient :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) ≃L[ℝ] E)
    (u : ((fderiv ℝ f x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker))
    (hu : u ∈ (rankSelectedOrthogonalProductChart f hf x).target)
    (hdet : (fderiv ℝ (ambientizedRankSelectedProductChart f hf x target_to_ambient)
      ((rankSelectedOrthogonalProductChart f hf x).symm u)).det ≠ 0) :
    (fderiv ℝ (rankSelectedOrthogonalProductChart f hf x)
      ((rankSelectedOrthogonalProductChart f hf x).symm u)).toLinearMap.comp
      (fderiv ℝ (rankSelectedOrthogonalProductChart f hf x).symm u).toLinearMap =
        LinearMap.id := by
  let chart := rankSelectedOrthogonalProductChart f hf x
  have hchart_diff : Differentiable ℝ chart := by
    rw [← rankSelectedProductCoordinate_eq_chart f hf x]
    exact (contDiff_rankSelectedProductCoordinate f hf x).differentiable one_ne_zero
  have hforward : HasFDerivAt chart (fderiv ℝ chart (chart.symm u)) (chart.symm u) :=
    (hchart_diff (chart.symm u)).hasFDerivAt
  have hinverse : HasFDerivAt chart.symm (fderiv ℝ chart.symm u) u :=
    ((contDiffAt_rankSelectedOrthogonalProductChart_symm_of_ambientDet_ne_zero
      f hf x target_to_ambient u hu hdet).differentiableAt (by norm_num)).hasFDerivAt
  have hvalue : (fun v => chart (chart.symm v)) =ᶠ[𝓝 u] id :=
    chart.eventually_right_inverse hu
  exact fderiv_comp_eq_id_of_eventuallyEq_id chart chart.symm u hforward hinverse hvalue

/-- The reverse derivative identity on the literal source side.  Together
with the preceding target-side identity, this gives a genuine local inverse
differential pair rather than merely a nonzero determinant slogan. -/
theorem fderiv_rankSelectedOrthogonalProductChart_symm_comp_fderiv_eq_id
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x z : E)
    (target_to_ambient :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) ≃L[ℝ] E)
    (hz : z ∈ (rankSelectedOrthogonalProductChart f hf x).source)
    (hdet : (fderiv ℝ (ambientizedRankSelectedProductChart f hf x target_to_ambient) z).det ≠ 0) :
    (fderiv ℝ (rankSelectedOrthogonalProductChart f hf x).symm
      ((rankSelectedOrthogonalProductChart f hf x) z)).toLinearMap.comp
      (fderiv ℝ (rankSelectedOrthogonalProductChart f hf x) z).toLinearMap =
        LinearMap.id := by
  let chart := rankSelectedOrthogonalProductChart f hf x
  have hy : chart z ∈ chart.target := chart.map_source hz
  have hdet_target : (fderiv ℝ
      (ambientizedRankSelectedProductChart f hf x target_to_ambient)
      (chart.symm (chart z))).det ≠ 0 := by
    rw [chart.left_inv hz]
    exact hdet
  have hforward : HasFDerivAt chart (fderiv ℝ chart z) z := by
    rw [← rankSelectedProductCoordinate_eq_chart f hf x]
    exact ((contDiff_rankSelectedProductCoordinate f hf x).differentiable one_ne_zero z).hasFDerivAt
  have hinverse : HasFDerivAt chart.symm (fderiv ℝ chart.symm (chart z)) (chart z) := by
    exact ((contDiffAt_rankSelectedOrthogonalProductChart_symm_of_ambientDet_ne_zero
      f hf x target_to_ambient (chart z) hy hdet_target).differentiableAt (by norm_num)).hasFDerivAt
  have hvalue : (fun v => chart.symm (chart v)) =ᶠ[𝓝 z] id :=
    chart.eventually_left_inverse hz
  exact fderiv_comp_eq_id_of_eventuallyEq_id chart.symm chart z hinverse hforward hvalue

/-- Concrete rank-selected-chart form of the preceding implication.  On an
owned fixed residual slice, the kernel of the first frozen chart coordinate
is contained in the kernel of the true forward derivative.  The literal
fibre condition remains an explicit eventual equality, which is exactly what
the NSR-S ownership layer supplies. -/
theorem fderiv_forward_apply_eq_zero_of_rankSelectedChart_first_zero
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (target_to_ambient :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) ≃L[ℝ] E)
    (a : (fderiv ℝ f x).toLinearMap.range)
    (u : (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)
    (c : F)
    (hu : (a, u) ∈ (rankSelectedOrthogonalProductChart f hf x).target)
    (hdet : (fderiv ℝ (ambientizedRankSelectedProductChart f hf x target_to_ambient)
      ((rankSelectedOrthogonalProductChart f hf x).symm (a, u))).det ≠ 0)
    (hvalue : (fun v => f ((rankSelectedOrthogonalProductChart f hf x).symm (a, v))) =ᶠ[𝓝 u]
      fun _ => c)
    (w : E)
    (hw : (fderiv ℝ (rankSelectedOrthogonalProductChart f hf x)
      ((rankSelectedOrthogonalProductChart f hf x).symm (a, u)) w).1 = 0) :
    fderiv ℝ f ((rankSelectedOrthogonalProductChart f hf x).symm (a, u)) w = 0 := by
  let chart := rankSelectedOrthogonalProductChart f hf x
  have hforward : HasFDerivAt f (fderiv ℝ f (chart.symm (a, u)))
      (chart.symm (a, u)) :=
    ((hf.differentiable one_ne_zero) (chart.symm (a, u))).hasFDerivAt
  have hH : HasFDerivAt chart.symm (fderiv ℝ chart.symm (a, u)) (a, u) :=
    ((contDiffAt_rankSelectedOrthogonalProductChart_symm_of_ambientDet_ne_zero
      f hf x target_to_ambient (a, u) hu hdet).differentiableAt (by norm_num)).hasFDerivAt
  have hz : chart.symm (a, u) ∈ chart.source := chart.map_target hu
  have hleft_raw := fderiv_rankSelectedOrthogonalProductChart_symm_comp_fderiv_eq_id
    f hf x (chart.symm (a, u)) target_to_ambient hz hdet
  have hright : chart (chart.symm (a, u)) = (a, u) := chart.right_inv hu
  have hleft : (fderiv ℝ chart.symm (a, u)).comp
      (fderiv ℝ chart (chart.symm (a, u))) = ContinuousLinearMap.id ℝ E := by
    apply ContinuousLinearMap.ext
    intro v
    have happly := congrArg (fun L : E →ₗ[ℝ] E => L v) hleft_raw
    rw [hright] at happly
    exact happly
  exact forward_apply_eq_zero_of_frozen_first_derivative_zero
    f chart chart.symm a u c hforward hH hleft hvalue w hw

/-- The first differential block of the literal rank-selected chart is
exactly the differential of the frozen derivative-range residual.  This is
an equality of derivatives at the *live* point, rather than an identification
of the frozen residual with the original nonlinear residual. -/
theorem fst_fderiv_rankSelectedOrthogonalProductChart_apply
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x z w : E) :
    (fderiv ℝ (rankSelectedOrthogonalProductChart f hf x) z w).1 =
      fderiv ℝ (derivativeRangeResidual f x) z w := by
  rw [← rankSelectedProductCoordinate_eq_chart f hf x]
  rw [fderiv_rankSelectedProductCoordinate f hf x z]
  rfl

/-- At every live point, differentiating the frozen projected residual means
composing the live forward derivative with the projection fixed at the cell
base.  Unlike the same statement at the base point, this keeps the
nonlinearity of `fderiv f z` visible. -/
theorem fderiv_frozenDerivativeRangeResidual_at
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x z : E) :
    fderiv ℝ (derivativeRangeResidual f x) z =
      (derivativeRangeProjection (fderiv ℝ f x)).comp (fderiv ℝ f z) := by
  change fderiv ℝ (fun y => derivativeRangeProjection (fderiv ℝ f x) (f y)) z = _
  have hforward : HasFDerivAt f (fderiv ℝ f z) z :=
    ((hf.differentiable one_ne_zero) z).hasFDerivAt
  have hprojection : HasFDerivAt (derivativeRangeProjection (fderiv ℝ f x))
      (derivativeRangeProjection (fderiv ℝ f x)) (f z) :=
    (derivativeRangeProjection (fderiv ℝ f x)).hasFDerivAt
  exact (hprojection.comp z hforward).fderiv

/-- The projection direction of the frozen/live kernel comparison is formal:
every true derivative-kernel vector is also killed by the residual frozen at
the cell base. -/
theorem frozenDerivativeRangeResidual_apply_eq_zero_of_forward_apply_eq_zero
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x z w : E)
    (hw : fderiv ℝ f z w = 0) :
    fderiv ℝ (derivativeRangeResidual f x) z w = 0 := by
  rw [fderiv_frozenDerivativeRangeResidual_at f hf x z]
  simp [hw]

/-- The frozen residual remains a submersion at a determinant-regular point
of the rank-selected chart.  This does not invoke a variable-rank theorem:
the inverse differential supplies an explicit preimage for each first-block
direction. -/
theorem range_fderiv_frozenDerivativeRangeResidual_eq_top_of_rankSelectedChart
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (target_to_ambient :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) ≃L[ℝ] E)
    (a : (fderiv ℝ f x).toLinearMap.range)
    (u : (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)
    (hu : (a, u) ∈ (rankSelectedOrthogonalProductChart f hf x).target)
    (hdet : (fderiv ℝ (ambientizedRankSelectedProductChart f hf x target_to_ambient)
      ((rankSelectedOrthogonalProductChart f hf x).symm (a, u))).det ≠ 0) :
    (fderiv ℝ (derivativeRangeResidual f x)
      ((rankSelectedOrthogonalProductChart f hf x).symm (a, u))).toLinearMap.range = ⊤ := by
  let chart := rankSelectedOrthogonalProductChart f hf x
  let z := chart.symm (a, u)
  rw [LinearMap.range_eq_top]
  intro y
  let w := fderiv ℝ chart.symm (a, u) (y, 0)
  refine ⟨w, ?_⟩
  have hcomp := fderiv_rankSelectedOrthogonalProductChart_comp_fderiv_symm_eq_id
    f hf x target_to_ambient (a, u) hu hdet
  have hfirst :
      (fderiv ℝ chart z (fderiv ℝ chart.symm (a, u) (y, 0))).1 = y := by
    have happly := congrArg (fun L => (L (y, 0)).1) hcomp
    simpa [chart, z] using happly
  change fderiv ℝ (derivativeRangeResidual f x) z w = y
  rw [← fst_fderiv_rankSelectedOrthogonalProductChart_apply f hf x z w]
  simpa [w] using hfirst

/-- Finite-dimensional rank stability from an exact kernel identity and a
surjective comparison map.  This is the algebraic step that turns the owned
kernel equivalence into an actual constant-rank certificate, with no appeal
to a pseudoinverse. -/
theorem finrank_range_eq_of_ker_eq_of_comparison_range_eq_top
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (A : E →ₗ[ℝ] F) (B : E →ₗ[ℝ] G)
    (hker : A.ker = B.ker) (hrange : B.range = ⊤) :
    Module.finrank ℝ A.range = Module.finrank ℝ G := by
  have hA := A.finrank_range_add_finrank_ker
  have hB := B.finrank_range_add_finrank_ker
  have hker_dim : Module.finrank ℝ A.ker = Module.finrank ℝ B.ker := by rw [hker]
  have hrange_dim : Module.finrank ℝ B.range = Module.finrank ℝ G := by
    rw [hrange]
    exact _root_.finrank_top ℝ G
  omega

/-- The abstract frozen-kernel bridge is realized on one actual NSR-S owned
product ball.  On the distinguished fixed residual slice, every vector whose
first frozen-chart derivative vanishes is killed by the true forward
derivative.  The proof uses the same derived ball for target membership,
literal ownership, nonzero ambient determinant, and inverse regularity. -/
theorem exists_owned_rankSelectedChart_firstKernel_subset_forwardKernel_ball
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d) :
    ∃ r : ℝ, 0 < r ∧
      ∀ u ∈ Metric.ball
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 r,
        ∀ w : NSRSAmbient d,
          (fderiv ℝ (rankSelectedOrthogonalProductChart data.forward
            (hclean.1.of_le (by norm_num)) x)
            ((rankSelectedOrthogonalProductChart data.forward
              (hclean.1.of_le (by norm_num)) x).symm
                ((rankSelectedOrthogonalProductChart data.forward
                  (hclean.1.of_le (by norm_num)) x x).1, u)) w).1 = 0 →
          fderiv ℝ data.forward
            ((rankSelectedOrthogonalProductChart data.forward
              (hclean.1.of_le (by norm_num)) x).symm
                ((rankSelectedOrthogonalProductChart data.forward
                  (hclean.1.of_le (by norm_num)) x x).1, u)) w = 0 := by
  rcases exists_owned_c1_inverseProductBall data hclean howner alpha hx target_to_ambient with
    ⟨r, hr, htarget, howned, hregular⟩
  let chart := rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  let a := (chart x).1
  refine ⟨r, hr, ?_⟩
  intro u hu w hw
  have hq : (a, u) ∈ Metric.ball (chart x).1 r ×ˢ Metric.ball (chart x).2 r := by
    exact ⟨Metric.mem_ball.mpr (by simpa [a] using hr), hu⟩
  have htarget_q : (a, u) ∈ chart.target := htarget hq
  have hdet_q : (fderiv ℝ
      (ambientizedRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x target_to_ambient)
      (chart.symm (a, u))).det ≠ 0 := (hregular (a, u) hq).1
  have hlocal_u : ∀ᶠ v in 𝓝 u, v ∈ Metric.ball (chart x).2 r :=
    Metric.isOpen_ball.mem_nhds hu
  have hvalue : (fun v => data.forward (chart.symm (a, v))) =ᶠ[𝓝 u]
      fun _ => data.target := by
    filter_upwards [hlocal_u] with v hv
    have hqv : (a, v) ∈ Metric.ball (chart x).1 r ×ˢ Metric.ball (chart x).2 r := by
      exact ⟨Metric.mem_ball.mpr (by simpa [a] using hr), hv⟩
    have hstratum : chart.symm (a, v) ∈ data.stratum alpha := by
      apply (howned (a, v) hqv).mpr
      change (chart x).1 = derivativeRangeProjection (fderiv ℝ data.forward x)
        (data.forward x)
      rw [rankSelectedOrthogonalProductChart_fst]
    exact forward_eq_target_of_mem_stratum data alpha hstratum
  exact fderiv_forward_apply_eq_zero_of_rankSelectedChart_first_zero
    data.forward (hclean.1.of_le (by norm_num)) x target_to_ambient a u data.target
    htarget_q hdet_q hvalue w hw

/-- On the same owned NSR-S ball, the actual kernel of the frozen
derivative-range residual is contained in the kernel of the true derivative.
Together with the immediate projection direction, this is the nontrivial
local half of the frozen-versus-true kernel comparison. -/
theorem exists_owned_frozenResidualKernel_subset_forwardKernel_ball
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d) :
    ∃ r : ℝ, 0 < r ∧
      ∀ u ∈ Metric.ball
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 r,
        ∀ w : NSRSAmbient d,
          fderiv ℝ (derivativeRangeResidual data.forward x)
            ((rankSelectedOrthogonalProductChart data.forward
              (hclean.1.of_le (by norm_num)) x).symm
                ((rankSelectedOrthogonalProductChart data.forward
                  (hclean.1.of_le (by norm_num)) x x).1, u)) w = 0 →
          fderiv ℝ data.forward
            ((rankSelectedOrthogonalProductChart data.forward
              (hclean.1.of_le (by norm_num)) x).symm
                ((rankSelectedOrthogonalProductChart data.forward
                  (hclean.1.of_le (by norm_num)) x x).1, u)) w = 0 := by
  rcases exists_owned_rankSelectedChart_firstKernel_subset_forwardKernel_ball
    data hclean howner alpha hx target_to_ambient with ⟨r, hr, hball⟩
  refine ⟨r, hr, ?_⟩
  intro u hu w hw
  apply hball u hu w
  rw [fst_fderiv_rankSelectedOrthogonalProductChart_apply]
  exact hw

/-- The fixed residual and the true forward map have the same differential
kernel on one literally owned NSR-S fixed-slice ball.  The nontrivial
direction uses the local original-fibre identity; the reverse direction is
the frozen range projection.  This is a kernel statement only: it does not
identify their positive-cell normal Gram factors. -/
theorem exists_owned_frozenResidualKernel_iff_forwardKernel_ball
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d) :
    ∃ r : ℝ, 0 < r ∧
      ∀ u ∈ Metric.ball
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 r,
        ∀ w : NSRSAmbient d,
          fderiv ℝ (derivativeRangeResidual data.forward x)
            ((rankSelectedOrthogonalProductChart data.forward
              (hclean.1.of_le (by norm_num)) x).symm
                ((rankSelectedOrthogonalProductChart data.forward
                  (hclean.1.of_le (by norm_num)) x x).1, u)) w = 0 ↔
          fderiv ℝ data.forward
            ((rankSelectedOrthogonalProductChart data.forward
              (hclean.1.of_le (by norm_num)) x).symm
                ((rankSelectedOrthogonalProductChart data.forward
                  (hclean.1.of_le (by norm_num)) x x).1, u)) w = 0 := by
  rcases exists_owned_frozenResidualKernel_subset_forwardKernel_ball
    data hclean howner alpha hx target_to_ambient with ⟨r, hr, hball⟩
  refine ⟨r, hr, ?_⟩
  intro u hu w
  constructor
  · exact hball u hu w
  · exact frozenDerivativeRangeResidual_apply_eq_zero_of_forward_apply_eq_zero
      data.forward (hclean.1.of_le (by norm_num)) x _ w

/-- The owned fixed-slice ball carries a literal constant-rank certificate:
the true live derivative has the same range dimension as the derivative at
the selected stratum point.  It is derived from the checked kernel equality
and the chart-induced surjectivity of the frozen residual, not assumed as a
stratum field. -/
theorem exists_owned_forward_finrank_range_eq_base_ball
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d) :
    ∃ r : ℝ, 0 < r ∧
      ∀ u ∈ Metric.ball
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 r,
        Module.finrank ℝ (fderiv ℝ data.forward
          ((rankSelectedOrthogonalProductChart data.forward
            (hclean.1.of_le (by norm_num)) x).symm
              ((rankSelectedOrthogonalProductChart data.forward
                (hclean.1.of_le (by norm_num)) x x).1, u))).toLinearMap.range =
          Module.finrank ℝ (fderiv ℝ data.forward x).toLinearMap.range := by
  rcases exists_owned_frozenResidualKernel_iff_forwardKernel_ball
    data hclean howner alpha hx target_to_ambient with ⟨r₁, hr₁, hiff⟩
  rcases exists_owned_c1_inverseProductBall data hclean howner alpha hx target_to_ambient with
    ⟨r₂, hr₂, htarget, _howned, hregular⟩
  let chart := rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  let a := (chart x).1
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  intro u hu
  have hu₁ : u ∈ Metric.ball (chart x).2 r₁ := by
    exact Metric.mem_ball.mpr (lt_of_lt_of_le hu (min_le_left _ _))
  have hu₂ : u ∈ Metric.ball (chart x).2 r₂ := by
    exact Metric.mem_ball.mpr (lt_of_lt_of_le hu (min_le_right _ _))
  have hq₂ : (a, u) ∈ Metric.ball (chart x).1 r₂ ×ˢ Metric.ball (chart x).2 r₂ := by
    exact ⟨Metric.mem_ball.mpr (by simpa [a] using hr₂), hu₂⟩
  have htarget_q : (a, u) ∈ chart.target := htarget hq₂
  have hdet_q : (fderiv ℝ
      (ambientizedRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x target_to_ambient)
      (chart.symm (a, u))).det ≠ 0 := (hregular (a, u) hq₂).1
  have hker :
      (fderiv ℝ data.forward (chart.symm (a, u))).toLinearMap.ker =
        (fderiv ℝ (derivativeRangeResidual data.forward x) (chart.symm (a, u))).toLinearMap.ker := by
    ext w
    change fderiv ℝ data.forward (chart.symm (a, u)) w = 0 ↔
      fderiv ℝ (derivativeRangeResidual data.forward x) (chart.symm (a, u)) w = 0
    exact (hiff u (by simpa [chart] using hu₁) w).symm
  have hsurj := range_fderiv_frozenDerivativeRangeResidual_eq_top_of_rankSelectedChart
    data.forward (hclean.1.of_le (by norm_num)) x target_to_ambient a u htarget_q hdet_q
  exact finrank_range_eq_of_ker_eq_of_comparison_range_eq_top
    (fderiv ℝ data.forward (chart.symm (a, u))).toLinearMap
    (fderiv ℝ (derivativeRangeResidual data.forward x) (chart.symm (a, u))).toLinearMap
    hker hsurj

/-- At the selected slice base, an owned local stratum makes the true forward
map locally constant along the slice.  Hence the base tangent block belongs
to the true `DF` kernel.  This is an F-side statement; no nonlinear coarea
formula or cellwise frozen-Jacobian replacement is being asserted. -/
theorem fderiv_forward_comp_fderiv_inverseTangentSlice_eq_zero_of_eventually_mem_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : NSRSAmbient d)
    (u : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (hlocal : ∀ᶠ v in 𝓝 u, inverseTangentSlice data hclean x v ∈ data.stratum alpha)
    (hforward : HasFDerivAt data.forward
      (fderiv ℝ data.forward (inverseTangentSlice data hclean x u))
      (inverseTangentSlice data hclean x u))
    (htangent : HasFDerivAt (inverseTangentSlice data hclean x)
      (fderiv ℝ (inverseTangentSlice data hclean x) u) u) :
    (fderiv ℝ data.forward (inverseTangentSlice data hclean x u)).toLinearMap.comp
        (fderiv ℝ (inverseTangentSlice data hclean x) u).toLinearMap = 0 := by
  have hvalue : (fun v => data.forward (inverseTangentSlice data hclean x v)) =ᶠ[𝓝 u]
      fun _ => data.target := by
    filter_upwards [hlocal] with v hv
    exact forward_eq_target_of_mem_stratum data alpha hv
  exact fderiv_comp_eq_zero_of_eventuallyEq_const data.forward
    (inverseTangentSlice data hclean x) u data.target hforward htangent hvalue

/-- Pointwise form of the preceding certificate: every derivative vector of
an owned fixed-level slice lies in the true derivative kernel.  This is the
exact inclusion which later combines with a persisting normal minor and
finite-dimensional rank-nullity; it does not assert that a frozen kernel is
already equal to the true one. -/
theorem fderiv_inverseTangentSlice_apply_mem_forward_ker_of_eventually_mem_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : NSRSAmbient d)
    (u : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (hlocal : ∀ᶠ v in 𝓝 u, inverseTangentSlice data hclean x v ∈ data.stratum alpha)
    (hforward : HasFDerivAt data.forward
      (fderiv ℝ data.forward (inverseTangentSlice data hclean x u))
      (inverseTangentSlice data hclean x u))
    (htangent : HasFDerivAt (inverseTangentSlice data hclean x)
      (fderiv ℝ (inverseTangentSlice data hclean x) u) u)
    (v : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) :
    fderiv ℝ (inverseTangentSlice data hclean x) u v ∈
      (fderiv ℝ data.forward (inverseTangentSlice data hclean x u)).toLinearMap.ker := by
  change fderiv ℝ data.forward (inverseTangentSlice data hclean x u)
      (fderiv ℝ (inverseTangentSlice data hclean x) u v) = 0
  have hcomp := fderiv_forward_comp_fderiv_inverseTangentSlice_eq_zero_of_eventually_mem_stratum
    data hclean alpha x u hlocal hforward htangent
  have happly := congrArg (fun L => L v) hcomp
  simpa using happly

/-- Finite-dimensional completion of a pointwise tangency certificate.

The nonlinear argument first proves only that the differential of a local
slice is contained in the true derivative kernel.  Equality is not automatic:
it additionally needs that the slice differential has no collapsed tangent
direction and that its parameter space has the true kernel dimension.  This
lemma makes those two missing hypotheses explicit and upgrades inclusion to
an equality of subspaces.  It is deliberately independent of a chosen chart,
so later J3 code cannot hide a rank argument inside a coordinate rewrite. -/
theorem range_eq_ker_of_comp_eq_zero_of_injective_of_finrank_eq
    {K E F : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : K →ₗ[ℝ] E) (B : E →ₗ[ℝ] F)
    (hcomp : B.comp A = 0)
    (hinj : Function.Injective A)
    (hdim : Module.finrank ℝ K = Module.finrank ℝ B.ker) :
    A.range = B.ker := by
  have hle : A.range ≤ B.ker := by
    intro y hy
    rcases hy with ⟨k, rfl⟩
    have happly := congrArg (fun L : K →ₗ[ℝ] F => L k) hcomp
    simpa using happly
  apply Submodule.eq_of_le_of_finrank_eq hle
  calc
    Module.finrank ℝ A.range = Module.finrank ℝ K :=
      LinearMap.finrank_range_of_inj hinj
    _ = Module.finrank ℝ B.ker := hdim

/-- A fixed-first-coordinate inverse slice has injective differential whenever
the ambient inverse differential has a certified linear left inverse.  This
is the precise regular-chart input required by the preceding range/kernel
upgrade; it does not assume that an injective nonlinear map has injective
derivative. -/
theorem injective_fderiv_fixedFst_of_leftInverse
    {A K E : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : A × K → E) (a : A) (u : K)
    (hH : HasFDerivAt H (fderiv ℝ H (a, u)) (a, u))
    (L : E →L[ℝ] A × K)
    (hleft : L.comp (fderiv ℝ H (a, u)) = ContinuousLinearMap.id ℝ (A × K)) :
    Function.Injective (fderiv ℝ (fun v => H (a, v)) u) := by
  intro v w hvw
  rw [fderiv_fixedFst_slice_eq_pure_tangent_block H a u hH] at hvw
  have hprod : (ContinuousLinearMap.inr ℝ A K) v =
      (ContinuousLinearMap.inr ℝ A K) w := by
    have happly := congrArg (fun q : E => L q) hvw
    change L (fderiv ℝ H (a, u) ((ContinuousLinearMap.inr ℝ A K) v)) =
      L (fderiv ℝ H (a, u) ((ContinuousLinearMap.inr ℝ A K) w)) at happly
    simpa [← ContinuousLinearMap.comp_apply, hleft] using happly
  exact congrArg Prod.snd hprod

/-- At every regular target coordinate of the actual rank-selected inverse
chart, the fixed-residual slice differential has no collapsed tangent
direction.  This is derived from the chart's differentiated right-inverse,
not from nonlinear injectivity of the slice. -/
theorem injective_fderiv_inverseTangentSlice_of_ambientDet_ne_zero
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d)
    (u : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (hu : ((rankSelectedOrthogonalProductChart data.forward
      (hclean.1.of_le (by norm_num)) x x).1, u) ∈
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).target)
    (hdet : (fderiv ℝ
      (ambientizedRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x target_to_ambient)
      ((rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).symm
          ((rankSelectedOrthogonalProductChart data.forward
            (hclean.1.of_le (by norm_num)) x x).1, u))).det ≠ 0) :
    Function.Injective (fderiv ℝ (inverseTangentSlice data hclean x) u) := by
  let chart := rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  let q : ((fderiv ℝ data.forward x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) :=
    ((chart x).1, u)
  have hq : q ∈ chart.target := by simpa [chart, q] using hu
  have hdet_q : (fderiv ℝ
      (ambientizedRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x target_to_ambient)
      (chart.symm q)).det ≠ 0 := by
    simpa [chart, q] using hdet
  have hH : HasFDerivAt chart.symm (fderiv ℝ chart.symm q) q := by
    have hcont : ContDiffAt ℝ 1 chart.symm q := by
      simpa [chart] using
        (contDiffAt_rankSelectedOrthogonalProductChart_symm_of_ambientDet_ne_zero
          data.forward (hclean.1.of_le (by norm_num)) x target_to_ambient q hq hdet_q)
    exact (hcont.differentiableAt (by norm_num)).hasFDerivAt
  have hleft_raw := fderiv_rankSelectedOrthogonalProductChart_comp_fderiv_symm_eq_id
    data.forward (hclean.1.of_le (by norm_num)) x target_to_ambient q hq hdet_q
  have hleft : (fderiv ℝ chart (chart.symm q)).comp (fderiv ℝ chart.symm q) =
      ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    intro v
    have happly := congrArg (fun L => L v) hleft_raw
    simpa [chart, ContinuousLinearMap.comp_apply] using happly
  change Function.Injective (fderiv ℝ (fun v => chart.symm ((chart x).1, v)) u)
  simpa [q] using
    (injective_fderiv_fixedFst_of_leftInverse chart.symm (chart x).1 u hH
      (fderiv ℝ chart (chart.symm q)) hleft)

/-- The fixed-residual slice is the full true tangent space at a regular
owned point once the already-certified local rank stability is supplied.

This is the local geometric endpoint of the kernel route: the slice is not
merely tangent to the true fibre, and no tangent direction of that fibre is
missing.  The theorem intentionally keeps the composition, injectivity, and
rank hypotheses visible; the next J3 determinant step still has to compare
the resulting *metric* tangent Jacobian with the live normal factor. -/
theorem range_fderiv_inverseTangentSlice_eq_forward_ker_of_rank_eq
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (u : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (hzero :
      (fderiv ℝ data.forward (inverseTangentSlice data hclean x u)).toLinearMap.comp
        (fderiv ℝ (inverseTangentSlice data hclean x) u).toLinearMap = 0)
    (hinj : Function.Injective (fderiv ℝ (inverseTangentSlice data hclean x) u))
    (hrank : Module.finrank ℝ
      (fderiv ℝ data.forward (inverseTangentSlice data hclean x u)).toLinearMap.range =
        Module.finrank ℝ (fderiv ℝ data.forward x).toLinearMap.range) :
    (fderiv ℝ (inverseTangentSlice data hclean x) u).toLinearMap.range =
      (fderiv ℝ data.forward (inverseTangentSlice data hclean x u)).toLinearMap.ker := by
  let A := (fderiv ℝ (inverseTangentSlice data hclean x) u).toLinearMap
  let B := (fderiv ℝ data.forward (inverseTangentSlice data hclean x u)).toLinearMap
  let B0 := (fderiv ℝ data.forward x).toLinearMap
  let K := (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
  have hbase_ker : K = B0.ker := by
    simpa [K, B0] using
      (ker_fderiv_derivativeRangeResidual_eq data.forward
        (hclean.1.of_le (by norm_num)) x)
  have hbase_dim : Module.finrank ℝ K = Module.finrank ℝ B0.ker := by rw [hbase_ker]
  have hbase_sum := LinearMap.finrank_range_add_finrank_ker B0
  have hlive_sum := LinearMap.finrank_range_add_finrank_ker B
  have hdim : Module.finrank ℝ K = Module.finrank ℝ B.ker := by
    change Module.finrank ℝ B.range = Module.finrank ℝ B0.range at hrank
    omega
  exact range_eq_ker_of_comp_eq_zero_of_injective_of_finrank_eq A B hzero hinj hdim

/-- An owned fixed-level ball carries a true F-side tangency certificate at
every point of that ball.  The normal coordinate is still frozen at `x`; the
statement only establishes the inclusion supplied by the literal fibre, and
therefore does not prematurely identify the variable normal bundle. -/
theorem exists_owned_fderiv_forward_comp_fderiv_inverseTangentSlice_eq_zero_on_ball
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d) :
    ∃ r : ℝ, 0 < r ∧
      ∀ u ∈ Metric.ball
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 r,
        (fderiv ℝ data.forward (inverseTangentSlice data hclean x u)).toLinearMap.comp
          (fderiv ℝ (inverseTangentSlice data hclean x) u).toLinearMap = 0 := by
  rcases exists_owned_c1_inverseTangentSlice_ball data hclean howner alpha hx target_to_ambient with
    ⟨r, hr, hball⟩
  refine ⟨r, hr, ?_⟩
  intro u hu
  apply fderiv_forward_comp_fderiv_inverseTangentSlice_eq_zero_of_eventually_mem_stratum
    data hclean alpha x u
  · filter_upwards [Metric.isOpen_ball.mem_nhds hu] with v hv
    exact (hball v hv).1
  · exact ((hclean.1.differentiable (by norm_num)) _).hasFDerivAt
  · exact ((hball u hu).2.differentiableAt (by norm_num)).hasFDerivAt

/-- One literal owned tangent ball carries the complete pointwise tangent
identification needed by the nonlinear joint-Jacobian calculation: the range
of the actual fixed-level slice differential is exactly the live `DF` kernel.
The radius is the explicit minimum of the independently derived target
regularity, tangency, and rank-stability radii.  No area formula, moving frame,
or frozen positive-cell Jacobian enters this result. -/
theorem exists_owned_range_fderiv_inverseTangentSlice_eq_forward_ker_ball
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d) :
    ∃ r : ℝ, 0 < r ∧
      ∀ u ∈ Metric.ball
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 r,
        (fderiv ℝ (inverseTangentSlice data hclean x) u).toLinearMap.range =
          (fderiv ℝ data.forward (inverseTangentSlice data hclean x u)).toLinearMap.ker := by
  rcases exists_owned_c1_inverseProductBall data hclean howner alpha hx target_to_ambient with
    ⟨rreg, hrreg, htarget, _howned, hregular⟩
  rcases exists_owned_fderiv_forward_comp_fderiv_inverseTangentSlice_eq_zero_on_ball
    data hclean howner alpha hx target_to_ambient with ⟨rtan, hrtan, htangent⟩
  rcases exists_owned_forward_finrank_range_eq_base_ball
    data hclean howner alpha hx target_to_ambient with ⟨rrank, hrrank, hrank⟩
  let r := min rreg (min rtan rrank)
  refine ⟨r, lt_min hrreg (lt_min hrtan hrrank), ?_⟩
  intro u hu
  let chart := rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  let a := (chart x).1
  have hu_reg : u ∈ Metric.ball (chart x).2 rreg := by
    exact Metric.mem_ball.mpr
      (lt_of_lt_of_le hu (min_le_left _ _))
  have hu_tan : u ∈ Metric.ball (chart x).2 rtan := by
    exact Metric.mem_ball.mpr
      (lt_of_lt_of_le hu (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hu_rank : u ∈ Metric.ball (chart x).2 rrank := by
    exact Metric.mem_ball.mpr
      (lt_of_lt_of_le hu (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hq : (a, u) ∈ Metric.ball (chart x).1 rreg ×ˢ
      Metric.ball (chart x).2 rreg := by
    exact ⟨Metric.mem_ball.mpr (by simpa [a] using hrreg), hu_reg⟩
  have htarget_q : (a, u) ∈ chart.target := htarget hq
  have hdet_q : (fderiv ℝ
      (ambientizedRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x target_to_ambient)
      (chart.symm (a, u))).det ≠ 0 := (hregular (a, u) hq).1
  have hinj : Function.Injective (fderiv ℝ (inverseTangentSlice data hclean x) u) := by
    apply injective_fderiv_inverseTangentSlice_of_ambientDet_ne_zero
      data hclean x target_to_ambient u
    · simpa [chart, a] using htarget_q
    · simpa [chart, a] using hdet_q
  apply range_fderiv_inverseTangentSlice_eq_forward_ker_of_rank_eq
    data hclean x u (htangent u (by simpa [chart] using hu_tan)) hinj
  exact hrank u (by simpa [chart] using hu_rank)

end

end VPSP.P2NSRSFrozenSliceKernel

#print axioms VPSP.P2NSRSFrozenSliceKernel.fderiv_forward_comp_fderiv_inverseTangentSlice_eq_zero_of_eventually_mem_stratum
#print axioms VPSP.P2NSRSFrozenSliceKernel.fderiv_inverseTangentSlice_apply_mem_forward_ker_of_eventually_mem_stratum
#print axioms VPSP.P2NSRSFrozenSliceKernel.range_eq_ker_of_comp_eq_zero_of_injective_of_finrank_eq
#print axioms VPSP.P2NSRSFrozenSliceKernel.injective_fderiv_inverseTangentSlice_of_ambientDet_ne_zero
#print axioms VPSP.P2NSRSFrozenSliceKernel.range_fderiv_inverseTangentSlice_eq_forward_ker_of_rank_eq
#print axioms VPSP.P2NSRSFrozenSliceKernel.exists_owned_fderiv_forward_comp_fderiv_inverseTangentSlice_eq_zero_on_ball
#print axioms VPSP.P2NSRSFrozenSliceKernel.exists_owned_range_fderiv_inverseTangentSlice_eq_forward_ker_ball
#print axioms VPSP.P2NSRSFrozenSliceKernel.fderiv_rankSelectedOrthogonalProductChart_comp_fderiv_symm_eq_id
#print axioms VPSP.P2NSRSFrozenSliceKernel.fderiv_rankSelectedOrthogonalProductChart_symm_comp_fderiv_eq_id
#print axioms VPSP.P2NSRSFrozenSliceKernel.fderiv_frozenDerivativeRangeResidual_at
#print axioms VPSP.P2NSRSFrozenSliceKernel.range_fderiv_frozenDerivativeRangeResidual_eq_top_of_rankSelectedChart
#print axioms VPSP.P2NSRSFrozenSliceKernel.exists_owned_frozenResidualKernel_iff_forwardKernel_ball
#print axioms VPSP.P2NSRSFrozenSliceKernel.exists_owned_forward_finrank_range_eq_base_ball
