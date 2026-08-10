import Research.NoiseSelectedRectification.P2NSRSInverseProductOwnership
import Research.NoiseSelectedRectification.P2StrictDerivativeMetricCell
import Research.NoiseSelectedRectification.P2NSRSEuclideanProductCoordinate
import Research.NoiseSelectedRectification.P2NSRSEuclideanProductOwnership

/-!
# Fixed-level tangent slices of owned NSR-S inverse product cells

The target posterior concerns one distinguished fibre, so its Hausdorff
calculation must not be obtained by evaluating an a.e.-level coarea formula
at that target.  This module supplies the first fixed-level object instead:
the actual inverse IFT chart restricted to the zero residual coordinate.  On
a derived compact tangent ball it is Lipschitz and lands in the literal owned
stratum.  No area formula, tangent Jacobian, or Hausdorff identity is claimed
here; those are separate A2--A5 nodes in `P2_N1_FIXED_LEVEL_AREA_BLUEPRINT`.
-/

namespace VPSP.P2NSRSFixedLevelSlice

open Filter Set Topology
open scoped NNReal
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1CleanStratumLocalRecognition
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RankSelectedInverseTubeDifferential
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSInverseProductOwnership
open VPSP.P2NSRSEuclideanProductCoordinate

noncomputable section

/-- The actual inverse IFT chart with its residual/range coordinate frozen at
the selected base value.  This is a literal fixed-target slice, not a
measurable selector and not a new chart supplied by the skeleton. -/
def inverseTangentSlice
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (u : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) :
    NSRSAmbient d :=
  (rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x).symm
      ((rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x x).1, u)

/-- The uniform two-point Taylor bound required of a candidate fixed-level
metric cell.  This is deliberately only a secant statement: tangential
Jacobian control remains a separate A2b obligation. -/
def inverseTangentSliceRemainderBound
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) (delta : ℝ)
    (U : Set (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U,
    ‖inverseTangentSlice data hclean x u - inverseTangentSlice data hclean x v -
      (((rankSelectedOrthogonalProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x).symm).toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ
          ((fderiv ℝ data.forward x).toLinearMap.range)
          ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))) (u - v)‖
      ≤ delta * ‖u - v‖

/-- The fixed-target slice is genuinely `C¹` at the selected tangent base;
this regularity is inherited from the strict-IFT inverse chart and the affine
insertion of a tangent coordinate. -/
theorem contDiffAt_inverseTangentSlice
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) :
    ContDiffAt ℝ 1 (inverseTangentSlice data hclean x)
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x x).2 := by
  let chart := rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  let insert : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker →
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) :=
    Prod.mk (chart x).1
  have hinverse := contDiffAt_rankSelectedOrthogonalProductChart_symm
    data.forward (hclean.1.of_le (by norm_num)) x
  have hinsert : ContDiffAt ℝ 1 insert (chart x).2 := by
    exact contDiffAt_const.prodMk contDiffAt_id
  have hcomp := hinverse.comp (chart x).2 hinsert
  change ContDiffAt ℝ 1 (fun u => chart.symm ((chart x).1, u)) (chart x).2
  rw [rankSelectedOrthogonalProductChart_fst]
  exact hcomp

/-- The owned fixed-level slice has a genuine pointwise `C¹` field on a
nontrivial tangent ball.  This does not reuse the base-point inverse theorem
away from its centre: the product ball is first shrunk through the actual
source-side nonzero ambient Jacobian, then the same inverse chart is shown
`C¹` at every inserted target coordinate.  This is the differentiability
input for the still-separate tangential metric-Jacobian node of A2b. -/
theorem exists_owned_c1_inverseTangentSlice_ball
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
        inverseTangentSlice data hclean x u ∈ data.stratum alpha ∧
        ContDiffAt ℝ 1 (inverseTangentSlice data hclean x) u := by
  rcases exists_owned_c1_inverseProductBall data hclean howner alpha hx target_to_ambient with
    ⟨r, hr, htarget, howned, hc1⟩
  let chart := rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  let insert : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker →
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) :=
    Prod.mk (chart x).1
  refine ⟨r, hr, ?_⟩
  intro u hu
  have hq : ((chart x).1, u) ∈
      (Metric.ball (chart x).1 r ×ˢ Metric.ball (chart x).2 r) := by
    exact ⟨Metric.mem_ball.mpr (by simp [hr]), hu⟩
  have hstratum := howned ((chart x).1, u) hq
  have hinverse := hc1 ((chart x).1, u) hq
  have hinsert : ContDiffAt ℝ 1 insert u :=
    contDiffAt_const.prodMk contDiffAt_id
  constructor
  · exact hstratum.mpr (by
      rw [rankSelectedOrthogonalProductChart_fst])
  · have hcomp := hinverse.2.comp u hinsert
    change ContDiffAt ℝ 1 (fun v => chart.symm ((chart x).1, v)) u
    rw [rankSelectedOrthogonalProductChart_fst]
    exact hcomp

/-- On the derived owned tangent ball, the actual slice derivative is a
continuous field.  This turns the prior base-only Jacobian calibration into
the correct analytic setting for a compact-cell metric-Jacobian window; the
window itself is intentionally a later finite-dimensional determinant step.
-/
theorem exists_owned_continuousOn_fderiv_inverseTangentSlice_ball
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
      (∀ u ∈ Metric.ball
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 r,
        inverseTangentSlice data hclean x u ∈ data.stratum alpha) ∧
      ContDiffOn ℝ 1 (inverseTangentSlice data hclean x)
        (Metric.ball (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 r) ∧
      ContinuousOn (fderiv ℝ (inverseTangentSlice data hclean x))
        (Metric.ball (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 r) := by
  rcases exists_owned_c1_inverseTangentSlice_ball data hclean howner alpha hx target_to_ambient with
    ⟨r, hr, hball⟩
  let base := (rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x x).2
  let U := Metric.ball base r
  have hcontdiff : ContDiffOn ℝ 1 (inverseTangentSlice data hclean x) U := by
    intro u hu
    exact (hball u hu).2.contDiffWithinAt
  refine ⟨r, hr, ?_, hcontdiff, ?_⟩
  · intro u hu
    exact (hball u hu).1
  · exact hcontdiff.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num)

/-- The fixed-target slice inherits a strict derivative, not merely a
pointwise derivative.  Consequently its two-point secant error is little-o of
the tangent-coordinate displacement near the selected base.  This is the
analytic input required for a shrinking-cell tangential Jacobian estimate; it
does not identify a finite-cell Hausdorff density. -/
theorem hasStrictFDerivAt_inverseTangentSlice
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) :
    HasStrictFDerivAt (inverseTangentSlice data hclean x)
      (((rankSelectedOrthogonalProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x).symm).toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ
          ((fderiv ℝ data.forward x).toLinearMap.range)
          ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)))
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x x).2 := by
  let chart := rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  let insert : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker →
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) :=
    Prod.mk (chart x).1
  have hinverse := hasStrictFDerivAt_rankSelectedOrthogonalProductChart_symm
    data.forward (hclean.1.of_le (by norm_num)) x
  have hinsert : HasStrictFDerivAt insert
      (ContinuousLinearMap.inr ℝ
        ((fderiv ℝ data.forward x).toLinearMap.range)
        ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
      (chart x).2 := by
    exact (hasStrictFDerivAt_const (chart x).1 (chart x).2).prodMk
      (hasStrictFDerivAt_id (chart x).2)
  have hcomp := hinverse.comp (chart x).2 hinsert
  change HasStrictFDerivAt (fun u => chart.symm ((chart x).1, u)) _ (chart x).2
  rw [rankSelectedOrthogonalProductChart_fst]
  exact hcomp

/-- The strict slice derivative produces a closed-ball secant certificate.
The ball is compact/Borel in the finite-dimensional tangent space; later
work must still intersect it with the owned product cell and prove an
independent tangential-Jacobian estimate. -/
theorem exists_closedBall_inverseTangentSlice_remainder
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) (delta : ℝ) (hdelta : 0 < delta) :
    ∃ r > 0, inverseTangentSliceRemainderBound data hclean x delta
      (Metric.closedBall
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 r) := by
  simpa [inverseTangentSliceRemainderBound] using
    VPSP.P2StrictDerivativeMetricCell.HasStrictFDerivAt.exists_closedBall_secant_remainder
      (hasStrictFDerivAt_inverseTangentSlice data hclean x) delta hdelta

/-- The fixed-target slice has the exact derivative obtained by first
inserting a tangent direction with frozen residual coordinate and then
applying the strict inverse-product derivative.  This is the local
fixed-level differential needed before an area formula can be attached; it
does not assert a global tangent Jacobian or a Hausdorff identity. -/
theorem hasFDerivAt_inverseTangentSlice
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) :
    HasFDerivAt (inverseTangentSlice data hclean x)
      (((rankSelectedOrthogonalProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x).symm).toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ
          ((fderiv ℝ data.forward x).toLinearMap.range)
          ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)))
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x x).2 := by
  let chart := rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  let insert : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker →
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) :=
    Prod.mk (chart x).1
  have hinverse := hasStrictFDerivAt_rankSelectedOrthogonalProductChart_symm
    data.forward (hclean.1.of_le (by norm_num)) x
  have hinsert : HasFDerivAt insert
      (ContinuousLinearMap.inr ℝ
        ((fderiv ℝ data.forward x).toLinearMap.range)
        ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
      (chart x).2 := by
    exact (hasFDerivAt_const (chart x).1 (chart x).2).prodMk
      (hasFDerivAt_id (chart x).2)
  have hcomp := hinverse.hasFDerivAt.comp (chart x).2 hinsert
  change HasFDerivAt (fun u => chart.symm ((chart x).1, u)) _ (chart x).2
  rw [rankSelectedOrthogonalProductChart_fst]
  exact hcomp

/-- At the base point, the inverse product differential maps the pure
tangent-coordinate block back to the literal ambient tangent vector.  It is
the tangent counterpart of the already formalized normal-block identity. -/
theorem rankSelectedOrthogonalProductChart_symm_derivative_apply_tangent
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (k : (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :
    (rankSelectedOrthogonalProductDerivativeEquiv f hf x).symm (0, k) = k := by
  rw [← orthogonalSubmersionChartDerivative_apply_tangent
    (fderiv ℝ (derivativeRangeResidual f x) x) k]
  exact (rankSelectedOrthogonalProductDerivativeEquiv f hf x).symm_apply_apply k

/-- The Fréchet derivative of the actual fixed-level slice at its base sends
each intrinsic tangent coordinate to that same literal ambient tangent
vector.  Thus the base tangential block is an isometric inclusion, rather
than an untracked Jacobian factor. -/
theorem fderiv_inverseTangentSlice_apply_eq_tangent
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (k : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) :
    fderiv ℝ (inverseTangentSlice data hclean x)
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x x).2 k = k := by
  rw [(hasFDerivAt_inverseTangentSlice data hclean x).fderiv]
  change (rankSelectedOrthogonalProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x).symm (0, k) = k
  exact rankSelectedOrthogonalProductChart_symm_derivative_apply_tangent
    data.forward (hclean.1.of_le (by norm_num)) x k

/-- Consequently the base fixed-level tangential derivative preserves the
intrinsic tangent norm.  This is a pointwise derivative-block identity; the
nonlinear cellwise area formula remains a separate analytic bridge. -/
theorem norm_fderiv_inverseTangentSlice_apply
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (k : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) :
    ‖fderiv ℝ (inverseTangentSlice data hclean x)
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x x).2 k‖ = ‖k‖ := by
  rw [fderiv_inverseTangentSlice_apply_eq_tangent]
  rfl

/-- The intrinsic metric Jacobian of the actual fixed-level tangent slice.
It is the rectangular `sqrt(det((D tau)^* D tau))` volume factor required by
the Euclidean area formula, not an ambient square-chart determinant and not
the normal Gram factor of the residual. -/
def inverseTangentSliceMetricJacobian
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (u : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) : ℝ :=
  (fderiv ℝ (inverseTangentSlice data hclean x) u).toLinearMap.normDet

/-- The fixed-level metric Jacobian is exactly one at its selected base:
the base tangential derivative is a literal linear isometry.  This pins down
the correct base area density before the separate nonlinear continuity and
compact-cell comparison are proved. -/
theorem inverseTangentSliceMetricJacobian_base_eq_one
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) :
    inverseTangentSliceMetricJacobian data hclean x
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x x).2 = 1 := by
  let base := (rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x x).2
  let J := ((rankSelectedOrthogonalProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x).symm).toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ
        ((fderiv ℝ data.forward x).toLinearMap.range)
        ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
  have hJderiv : fderiv ℝ (inverseTangentSlice data hclean x) base = J := by
    simpa [base, J] using
      (hasStrictFDerivAt_inverseTangentSlice data hclean x).hasFDerivAt.fderiv
  let i : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker →ₗᵢ[ℝ]
      NSRSAmbient d :=
    { toLinearMap := J.toLinearMap
      norm_map' := fun k => by
        rw [← hJderiv]
        exact norm_fderiv_inverseTangentSlice_apply data hclean x k }
  change (fderiv ℝ (inverseTangentSlice data hclean x) base).toLinearMap.normDet = 1
  rw [hJderiv]
  exact i.normDet_eq_one

/-- The rectangular slice Jacobian is the nonnegative square root of the
determinant of its pointwise Gram operator.  This explicit form is what makes
continuity of the field a finite-dimensional analytic question rather than a
new geometric assumption. -/
theorem inverseTangentSliceMetricJacobian_eq_sqrt_gram
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (u : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) :
    inverseTangentSliceMetricJacobian data hclean x u =
      √(((fderiv ℝ (inverseTangentSlice data hclean x) u).adjoint ∘L
        fderiv ℝ (inverseTangentSlice data hclean x) u).det) := by
  let D := fderiv ℝ (inverseTangentSlice data hclean x) u
  have hnonneg : 0 ≤ D.toLinearMap.normDet :=
    LinearMap.normDet_nonneg D.toLinearMap
  calc
    inverseTangentSliceMetricJacobian data hclean x u = D.toLinearMap.normDet := rfl
    _ = √(D.toLinearMap.normDet ^ 2) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hnonneg]
    _ = √((D.adjoint ∘L D).det) := by
      congr 1
      simpa using D.normDet_sq

/-- An absolute Jacobian window yields the lower and upper density bounds in
the exact form consumed by an injective area formula. -/
theorem inverseTangentSliceMetricJacobian_bounds_of_window
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (u : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (delta : ℝ)
    (hwindow : |inverseTangentSliceMetricJacobian data hclean x u - 1| < delta) :
    1 - delta < inverseTangentSliceMetricJacobian data hclean x u ∧
      inverseTangentSliceMetricJacobian data hclean x u < 1 + delta := by
  exact ⟨by linarith [(abs_lt.mp hwindow).1], by linarith [(abs_lt.mp hwindow).2]⟩

/-- If the local window has radius below one, the actual rectangular area
density is strictly positive throughout that window. -/
theorem inverseTangentSliceMetricJacobian_pos_of_window
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (u : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (delta : ℝ) (hdelta_lt_one : delta < 1)
    (hwindow : |inverseTangentSliceMetricJacobian data hclean x u - 1| < delta) :
    0 < inverseTangentSliceMetricJacobian data hclean x u := by
  have hlower := (inverseTangentSliceMetricJacobian_bounds_of_window
    data hclean x u delta hwindow).1
  linarith

/-- The just-derived same-chart `C¹` tangent ball makes the actual metric
Jacobian continuous on that ball.  No compactness or uniform Jacobian window
is claimed here; those require a subsequent explicit radius reduction. -/
theorem exists_owned_continuousOn_inverseTangentSliceMetricJacobian_ball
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
      (∀ u ∈ Metric.ball (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x x).2 r,
        inverseTangentSlice data hclean x u ∈ data.stratum alpha) ∧
      ContinuousOn (inverseTangentSliceMetricJacobian data hclean x)
        (Metric.ball (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 r) := by
  rcases exists_owned_continuousOn_fderiv_inverseTangentSlice_ball
      data hclean howner alpha hx target_to_ambient with
    ⟨r, hr, _hstratum, _hc1, hderiv⟩
  let U := Metric.ball (rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x x).2 r
  have hadjoint : ContinuousOn
      (fun u => (fderiv ℝ (inverseTangentSlice data hclean x) u).adjoint) U :=
    by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.adjoint.continuous.continuousOn.comp hderiv (Set.mapsTo_univ _ _))
  have hgram : ContinuousOn
      (fun u => (fderiv ℝ (inverseTangentSlice data hclean x) u).adjoint ∘L
        fderiv ℝ (inverseTangentSlice data hclean x) u) U :=
    hadjoint.clm_comp hderiv
  have hdet : ContinuousOn
      (fun u => ((fderiv ℝ (inverseTangentSlice data hclean x) u).adjoint ∘L
        fderiv ℝ (inverseTangentSlice data hclean x) u).det) U :=
    ContinuousLinearMap.continuous_det.continuousOn.comp hgram (Set.mapsTo_univ _ _)
  have hsqrt : ContinuousOn
      (fun u => √(((fderiv ℝ (inverseTangentSlice data hclean x) u).adjoint ∘L
        fderiv ℝ (inverseTangentSlice data hclean x) u).det)) U :=
    Real.continuous_sqrt.continuousOn.comp hdet (Set.mapsTo_univ _ _)
  refine ⟨r, hr, _hstratum, ?_⟩
  apply ContinuousOn.congr hsqrt ?_
  intro u hu
  exact inverseTangentSliceMetricJacobian_eq_sqrt_gram data hclean x u

/-- Every positive Jacobian tolerance admits one compact tangent ball on
which the actual fixed-level metric Jacobian is uniformly close to its exact
base value one.  The ball remains literally stratum-owned.  This is the
volumetric half of A2b; it is obtained from the real `C¹` field, not inferred
from the secant bounds. -/
theorem exists_owned_closedBall_inverseTangentSliceMetricJacobian_window
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d)
    (delta : ℝ) (hdelta : 0 < delta) :
    ∃ r : ℝ, 0 < r ∧
      ∀ u ∈ Metric.closedBall (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x x).2 r,
        inverseTangentSlice data hclean x u ∈ data.stratum alpha ∧
        |inverseTangentSliceMetricJacobian data hclean x u - 1| < delta := by
  rcases exists_owned_continuousOn_inverseTangentSliceMetricJacobian_ball
      data hclean howner alpha hx target_to_ambient with
    ⟨r0, hr0, hstratum, hcontinuous⟩
  let base := (rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x x).2
  let U := Metric.ball base r0
  have hbaseU : base ∈ U := Metric.mem_ball_self hr0
  have hcontAt : ContinuousAt (inverseTangentSliceMetricJacobian data hclean x) base :=
    (hcontinuous base hbaseU).continuousAt (Metric.ball_mem_nhds _ hr0)
  have hbaseJacobian : inverseTangentSliceMetricJacobian data hclean x base = 1 := by
    simpa [base] using inverseTangentSliceMetricJacobian_base_eq_one data hclean x
  have hnear : (inverseTangentSliceMetricJacobian data hclean x) ⁻¹' Metric.ball 1 delta ∈
      𝓝 base :=
    by simpa [hbaseJacobian] using
      hcontAt.preimage_mem_nhds (Metric.ball_mem_nhds
        (inverseTangentSliceMetricJacobian data hclean x base) hdelta)
  rcases Metric.mem_nhds_iff.mp
      (Filter.inter_mem hnear (Metric.ball_mem_nhds base hr0)) with
    ⟨R, hR, hball⟩
  let r := R / 2
  have hr : 0 < r := by
    dsimp [r]
    linarith
  have hrR : r < R := by
    dsimp [r]
    linarith
  refine ⟨r, hr, ?_⟩
  intro u hu
  have huR : u ∈ Metric.ball base R :=
    Metric.closedBall_subset_ball hrR hu
  have hu_all := hball huR
  constructor
  · exact hstratum u hu_all.2
  · simpa [Real.dist_eq] using hu_all.1

/-- The Jacobian window can be chosen on a closed owned ball which still
inherits continuity from the same inverse-chart `C¹` neighbourhood.  This is
kept separate from the bare window theorem because later area arguments need
both facts on one set: pointwise closeness alone is not a measurability or
integrability certificate. -/
theorem exists_owned_closedBall_inverseTangentSliceMetricJacobian_continuous_window
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d)
    (delta : ℝ) (hdelta : 0 < delta) :
    ∃ r : ℝ, 0 < r ∧
      (∀ u ∈ Metric.closedBall (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x x).2 r,
        inverseTangentSlice data hclean x u ∈ data.stratum alpha ∧
        |inverseTangentSliceMetricJacobian data hclean x u - 1| < delta) ∧
      ContinuousOn (inverseTangentSliceMetricJacobian data hclean x)
        (Metric.closedBall (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 r) := by
  rcases exists_owned_continuousOn_inverseTangentSliceMetricJacobian_ball
      data hclean howner alpha hx target_to_ambient with
    ⟨r_cont, hr_cont, howned_cont, hcont⟩
  rcases exists_owned_closedBall_inverseTangentSliceMetricJacobian_window
      data hclean howner alpha hx target_to_ambient delta hdelta with
    ⟨r_window, hr_window, hwindow⟩
  let r := min (r_cont / 2) r_window
  have hr : 0 < r := by
    dsimp [r]
    exact lt_min (by linarith) hr_window
  refine ⟨r, hr, ?_, ?_⟩
  · intro u hu
    exact hwindow u (Metric.closedBall_subset_closedBall (min_le_right _ _) hu)
  · apply hcont.mono
    intro u hu
    exact Metric.closedBall_subset_ball (show r < r_cont by
      dsimp [r]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)) hu

/-- On a sufficiently small neighbourhood of the tangent base, the actual
fixed-level slice is `(1 + δ)`-Lipschitz for every positive tolerance `δ`.
This is a quantitative consequence of strict differentiability and the
isometric base tangent block, not a user-provided chart constant. -/
theorem exists_neighborhood_lipschitzOnWith_inverseTangentSlice
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) (delta : ℝ≥0) (hdelta : 0 < delta) :
    ∃ U ∈ 𝓝 (rankSelectedOrthogonalProductChart data.forward
      (hclean.1.of_le (by norm_num)) x x).2,
      LipschitzOnWith (1 + delta) (inverseTangentSlice data hclean x) U := by
  let base := (rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x x).2
  let J := ((rankSelectedOrthogonalProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x).symm).toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ
        ((fderiv ℝ data.forward x).toLinearMap.range)
        ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
  have hJderiv : fderiv ℝ (inverseTangentSlice data hclean x) base = J := by
    simpa [base, J] using
      (hasStrictFDerivAt_inverseTangentSlice data hclean x).hasFDerivAt.fderiv
  have hJ : ‖J‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound J zero_le_one fun k => ?_
    rw [← hJderiv]
    rw [norm_fderiv_inverseTangentSlice_apply]
    simp
  have hJnn : ‖J‖₊ ≤ 1 := by
    exact_mod_cast hJ
  have hlt : ‖J‖₊ < 1 + delta :=
    lt_of_le_of_lt hJnn (lt_add_of_pos_right _ hdelta)
  have hstrict := hasStrictFDerivAt_inverseTangentSlice data hclean x
  simpa [base, J] using hstrict.exists_lipschitzOnWith_of_nnnorm_lt (1 + delta) hlt

/-- The complete inverse product differential splits at the base into the
true inverse normal block and the literal tangent inclusion.  This makes the
normal/tangent separation explicit before a determinant or area formula is
used: the only nontrivial base volume coefficient lies in the normal block. -/
theorem rankSelectedOrthogonalProductChart_symm_derivative_apply_block
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (q : (fderiv ℝ f x).toLinearMap.range)
    (k : (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :
    (rankSelectedOrthogonalProductDerivativeEquiv f hf x).symm (q, k) =
      (rankSelectedNormalRestrictionEquiv f x).symm q + k := by
  let n : submersionNormalSpace f x :=
    (rankSelectedNormalRestrictionEquiv f x).symm q
  have hn : rankSelectedNormalRestriction f x n = q := by
    exact (rankSelectedNormalRestrictionEquiv f x).apply_symm_apply q
  calc
    (rankSelectedOrthogonalProductDerivativeEquiv f hf x).symm (q, k) =
        (rankSelectedOrthogonalProductDerivativeEquiv f hf x).symm
          (rankSelectedNormalRestriction f x n, 0) +
          (rankSelectedOrthogonalProductDerivativeEquiv f hf x).symm (0, k) := by
      rw [← map_add]
      simp [hn]
    _ = n + k := by
      rw [rankSelectedOrthogonalProductChart_symm_derivative_apply_normal,
        rankSelectedOrthogonalProductChart_symm_derivative_apply_tangent]
    _ = (rankSelectedNormalRestrictionEquiv f x).symm q + k := by
      rfl

/-- The same base inverse block identity in the explicit Euclidean product
coordinate used by normal-volume calculations.  This is not a raw-product
norm rewrite: the `WithLp 2` transport is applied explicitly before the
existing normal/tangent block formula is used. -/
theorem euclideanRankSelectedProductDerivativeEquiv_symm_apply_block
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (q : (fderiv ℝ f x).toLinearMap.range)
    (k : (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :
    (euclideanRankSelectedProductDerivativeEquiv f hf x).symm
      (WithLp.toLp 2 (q, k)) =
        (rankSelectedNormalRestrictionEquiv f x).symm q + k := by
  change (rankSelectedOrthogonalProductDerivativeEquiv f hf x).symm
      ((WithLp.prodContinuousLinearEquiv 2 ℝ
        ((fderiv ℝ f x).toLinearMap.range)
        ((fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker))
        (WithLp.toLp 2 (q, k))) = _
  simpa using rankSelectedOrthogonalProductChart_symm_derivative_apply_block f hf x q k

/-- The Euclidean inverse block has the genuine orthogonal normal/tangent
Pythagorean decomposition.  In particular, the inverse normal distortion is
the only non-isometric component at the base; no max-product norm enters this
statement. -/
theorem sq_norm_euclideanRankSelectedProductDerivativeEquiv_symm_apply_block
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (q : (fderiv ℝ f x).toLinearMap.range)
    (k : (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :
    ‖(euclideanRankSelectedProductDerivativeEquiv f hf x).symm
      (WithLp.toLp 2 (q, k))‖ ^ 2 =
        ‖(rankSelectedNormalRestrictionEquiv f x).symm q‖ ^ 2 + ‖k‖ ^ 2 := by
  rw [euclideanRankSelectedProductDerivativeEquiv_symm_apply_block f hf x q k]
  have hk : (k : E) ∈ (fderiv ℝ f x).toLinearMap.ker := by
    rw [← ker_fderiv_derivativeRangeResidual_eq f hf x]
    exact k.property
  have hinner : inner ℝ ((rankSelectedNormalRestrictionEquiv f x).symm q : E) (k : E) = 0 := by
    exact Submodule.inner_left_of_mem_orthogonal hk
      ((rankSelectedNormalRestrictionEquiv f x).symm q).property
  simpa [pow_two] using
    (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      ((rankSelectedNormalRestrictionEquiv f x).symm q : E) (k : E) hinner)

/-- Every owned regular stratum point has a derived compact tangent cell on
which the fixed-target inverse slice is Borel-domain, Lipschitz, injective,
and takes values in the literal stratum.  The chart validity and radius are
inherited from the one existing inverse-product cell. -/
theorem exists_compact_lipschitz_owned_inverseTangentSlice
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    [MeasurableSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [BorelSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [MeasurableSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    [BorelSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)] :
    ∃ K : ℝ≥0, ∃ rho : ℝ, 0 < rho ∧
      IsCompact (Metric.closedBall
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 rho) ∧
      MeasurableSet (Metric.closedBall
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 rho) ∧
      LipschitzOnWith K (inverseTangentSlice data hclean x)
        (Metric.closedBall
          (rankSelectedOrthogonalProductChart data.forward
            (hclean.1.of_le (by norm_num)) x x).2 rho) ∧
      Set.InjOn (inverseTangentSlice data hclean x)
        (Metric.closedBall
          (rankSelectedOrthogonalProductChart data.forward
            (hclean.1.of_le (by norm_num)) x x).2 rho) ∧
      ∀ u ∈ Metric.closedBall
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 rho,
        inverseTangentSlice data hclean x u ∈ data.stratum alpha := by
  rcases exists_compact_lipschitz_owned_inverseProductSubcell
    data hclean howner alpha hx with
    ⟨K, rho, hrho, htarget, hcompact, hmeas, hlip, hslice⟩
  let chart := rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  let tangentCell := Metric.closedBall (chart x).2 rho
  let productCell := Metric.closedBall (chart x).1 rho ×ˢ tangentCell
  have hmaps : Set.MapsTo (Prod.mk (chart x).1) tangentCell productCell := by
    intro u hu
    exact ⟨Metric.mem_closedBall_self hrho.le, hu⟩
  refine ⟨K, rho, hrho, isCompact_closedBall _ _, Metric.isClosed_closedBall.measurableSet,
    ?_, ?_, ?_⟩
  · have hcomp := hlip.comp (LipschitzWith.prodMk_left (chart x).1).lipschitzOnWith hmaps
    change LipschitzOnWith K (fun u => chart.symm ((chart x).1, u)) tangentCell
    simpa [Function.comp_def, chart, tangentCell, productCell] using hcomp
  · intro u hu v hv huv
    have hu_target : ((chart x).1, u) ∈ chart.target := htarget (hmaps hu)
    have hv_target : ((chart x).1, v) ∈ chart.target := htarget (hmaps hv)
    have hpairs : ((chart x).1, u) = ((chart x).1, v) := by
      apply chart.symm.injOn hu_target hv_target
      change chart.symm ((chart x).1, u) = chart.symm ((chart x).1, v) at huv
      exact huv
    exact congrArg Prod.snd hpairs
  · intro u hu
    have hq : ((chart x).1, u) ∈ productCell := hmaps hu
    have hs := hslice ((chart x).1, u) (by simpa [chart, tangentCell, productCell] using hq)
    change chart.symm ((chart x).1, u) ∈ data.stratum alpha
    apply hs.mpr
    rfl

/-- Every owned stratum point admits one compact Borel slice cell on which
all already-derived geometric controls coexist: ownership, injectivity,
Lipschitz regularity, and the strict two-point remainder.  The result still
does not assert the lower secant bound or a tangential area density. -/
theorem exists_compact_borel_inverseTangentSlice_metric_cell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    [MeasurableSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [BorelSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [MeasurableSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    [BorelSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    (delta : ℝ) (hdelta : 0 < delta) :
    ∃ K : ℝ≥0, ∃ cell : Set
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker,
      IsCompact cell ∧ MeasurableSet cell ∧
      LipschitzOnWith K (inverseTangentSlice data hclean x) cell ∧
      Set.InjOn (inverseTangentSlice data hclean x) cell ∧
      (∀ u ∈ cell, inverseTangentSlice data hclean x u ∈ data.stratum alpha) ∧
      inverseTangentSliceRemainderBound data hclean x delta cell := by
  rcases exists_compact_lipschitz_owned_inverseTangentSlice
    data hclean howner alpha hx with
    ⟨K, rho, hrho, hcompact, hmeas, hlip, hinj, howned⟩
  rcases exists_closedBall_inverseTangentSlice_remainder
    data hclean x delta hdelta with ⟨r, hr, hrem⟩
  let base := (rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x x).2
  let ownedCell := Metric.closedBall base rho
  let remainderCell := Metric.closedBall base r
  let cell := ownedCell ∩ remainderCell
  refine ⟨K, cell, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hcompact.inter (isCompact_closedBall _ _)
  · exact hmeas.inter Metric.isClosed_closedBall.measurableSet
  · exact hlip.mono Set.inter_subset_left
  · exact hinj.mono Set.inter_subset_left
  · intro u hu
    exact howned u hu.1
  · intro u hu v hv
    exact hrem u hu.2 v hv.2

/-- The fixed-level area cell packages the two genuinely different ingredients
needed before invoking a Euclidean area formula on the same Borel set:
the strict two-point remainder (hence the eventual bi-Lipschitz estimates) and
the pointwise rectangular metric-Jacobian window.  The latter is proved from
the actual `C¹` differential field, rather than guessed from secant bounds.

The ambientization is used only to transport the literal source-chart
regularity to the inverse slice.  It does not change the intrinsic tangent
metric Jacobian appearing in the conclusion. -/
theorem exists_compact_borel_inverseTangentSlice_area_cell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    [MeasurableSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [BorelSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [MeasurableSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    [BorelSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d)
    (delta : ℝ) (hdelta : 0 < delta) :
    ∃ K : ℝ≥0, ∃ cell : Set
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker,
      IsCompact cell ∧ MeasurableSet cell ∧
      LipschitzOnWith K (inverseTangentSlice data hclean x) cell ∧
      Set.InjOn (inverseTangentSlice data hclean x) cell ∧
      (∀ u ∈ cell, inverseTangentSlice data hclean x u ∈ data.stratum alpha) ∧
      inverseTangentSliceRemainderBound data hclean x delta cell ∧
      (∀ u ∈ cell,
        |inverseTangentSliceMetricJacobian data hclean x u - 1| < delta) := by
  rcases exists_compact_borel_inverseTangentSlice_metric_cell
      data hclean howner alpha hx delta hdelta with
    ⟨K, remainderCell, hcompact, hmeas, hlip, hinj, howned, hrem⟩
  rcases exists_owned_closedBall_inverseTangentSliceMetricJacobian_window
      data hclean howner alpha hx target_to_ambient delta hdelta with
    ⟨r, hr, hjacobian⟩
  let base := (rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x x).2
  let jacobianCell := Metric.closedBall base r
  let cell := remainderCell ∩ jacobianCell
  refine ⟨K, cell, hcompact.inter (isCompact_closedBall _ _),
    hmeas.inter Metric.isClosed_closedBall.measurableSet,
    hlip.mono Set.inter_subset_left, hinj.mono Set.inter_subset_left, ?_, ?_, ?_⟩
  · intro u hu
    exact howned u hu.1
  · intro u hu v hv
    exact hrem u hu.1 v hv.1
  · intro u hu
    exact (hjacobian u hu.2).2

/-- A uniform strict-derivative remainder together with the isometric base
tangent block gives the missing lower secant estimate.  This is a purely
metric conclusion; it still does not provide a pointwise tangential
Jacobian, which must be controlled separately for the area formula. -/
theorem lower_secant_of_inverseTangentSlice_remainder
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) (delta : ℝ)
    (cell : Set (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (hrem : inverseTangentSliceRemainderBound data hclean x delta cell) :
    ∀ u ∈ cell, ∀ v ∈ cell,
      (1 - delta) * ‖u - v‖ ≤
        ‖inverseTangentSlice data hclean x u - inverseTangentSlice data hclean x v‖ := by
  let base := (rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x x).2
  let J := ((rankSelectedOrthogonalProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x).symm).toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ
        ((fderiv ℝ data.forward x).toLinearMap.range)
        ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
  have hJderiv : fderiv ℝ (inverseTangentSlice data hclean x) base = J := by
    simpa [base, J] using
      (hasStrictFDerivAt_inverseTangentSlice data hclean x).hasFDerivAt.fderiv
  intro u hu v hv
  have herr : ‖inverseTangentSlice data hclean x u - inverseTangentSlice data hclean x v -
      J (u - v)‖ ≤ delta * ‖u - v‖ := by
    simpa [inverseTangentSliceRemainderBound, J] using hrem u hu v hv
  have hJnorm : ‖J (u - v)‖ = ‖u - v‖ := by
    rw [← hJderiv]
    exact norm_fderiv_inverseTangentSlice_apply data hclean x (u - v)
  have htri : ‖J (u - v)‖ ≤
      ‖inverseTangentSlice data hclean x u - inverseTangentSlice data hclean x v‖ +
        ‖inverseTangentSlice data hclean x u - inverseTangentSlice data hclean x v - J (u - v)‖ := by
    calc
      ‖J (u - v)‖ = ‖(inverseTangentSlice data hclean x u - inverseTangentSlice data hclean x v) -
          (inverseTangentSlice data hclean x u - inverseTangentSlice data hclean x v - J (u - v))‖ := by
        congr 1
        abel
      _ ≤ _ := norm_sub_le _ _
  rw [hJnorm] at htri
  nlinarith

/-- The same remainder certificate also gives the matching upper secant
estimate.  Together with `lower_secant_of_inverseTangentSlice_remainder`,
this is the metric (bi-Lipschitz) half of A2b, not its Jacobian half. -/
theorem upper_secant_of_inverseTangentSlice_remainder
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) (delta : ℝ)
    (cell : Set (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (hrem : inverseTangentSliceRemainderBound data hclean x delta cell) :
    ∀ u ∈ cell, ∀ v ∈ cell,
      ‖inverseTangentSlice data hclean x u - inverseTangentSlice data hclean x v‖ ≤
        (1 + delta) * ‖u - v‖ := by
  let base := (rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x x).2
  let J := ((rankSelectedOrthogonalProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x).symm).toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ
        ((fderiv ℝ data.forward x).toLinearMap.range)
        ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
  have hJderiv : fderiv ℝ (inverseTangentSlice data hclean x) base = J := by
    simpa [base, J] using
      (hasStrictFDerivAt_inverseTangentSlice data hclean x).hasFDerivAt.fderiv
  intro u hu v hv
  have herr : ‖inverseTangentSlice data hclean x u - inverseTangentSlice data hclean x v -
      J (u - v)‖ ≤ delta * ‖u - v‖ := by
    simpa [inverseTangentSliceRemainderBound, J] using hrem u hu v hv
  have hJnorm : ‖J (u - v)‖ = ‖u - v‖ := by
    rw [← hJderiv]
    exact norm_fderiv_inverseTangentSlice_apply data hclean x (u - v)
  have htri : ‖inverseTangentSlice data hclean x u - inverseTangentSlice data hclean x v‖ ≤
      ‖J (u - v)‖ +
        ‖inverseTangentSlice data hclean x u - inverseTangentSlice data hclean x v - J (u - v)‖ := by
    calc
      ‖inverseTangentSlice data hclean x u - inverseTangentSlice data hclean x v‖ =
          ‖J (u - v) +
            (inverseTangentSlice data hclean x u - inverseTangentSlice data hclean x v - J (u - v))‖ := by
        congr 1
        abel
      _ ≤ _ := norm_add_le _ _
  rw [hJnorm] at htri
  nlinarith

/-- A single compact Borel cell carrying every local hypothesis for the
injective fixed-level area step.  Unlike a bare Lipschitz cell, this package
records both two-sided metric control and the independently controlled
rectangular metric Jacobian.  The nonlinear area identity itself remains an
explicit A3 obligation. -/
theorem exists_compact_borel_inverseTangentSlice_biLipschitz_area_cell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    [MeasurableSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [BorelSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [MeasurableSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    [BorelSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d)
    (delta : ℝ) (hdelta : 0 < delta) (hdelta_lt_one : delta < 1) :
    ∃ K : ℝ≥0, ∃ cell : Set
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker,
      IsCompact cell ∧ MeasurableSet cell ∧
      LipschitzOnWith K (inverseTangentSlice data hclean x) cell ∧
      Set.InjOn (inverseTangentSlice data hclean x) cell ∧
      (∀ u ∈ cell, inverseTangentSlice data hclean x u ∈ data.stratum alpha) ∧
      0 < 1 - delta ∧
      (∀ u ∈ cell, 0 < inverseTangentSliceMetricJacobian data hclean x u) ∧
      (∀ u ∈ cell, ∀ v ∈ cell,
        (1 - delta) * ‖u - v‖ ≤
          ‖inverseTangentSlice data hclean x u - inverseTangentSlice data hclean x v‖) ∧
      (∀ u ∈ cell, ∀ v ∈ cell,
        ‖inverseTangentSlice data hclean x u - inverseTangentSlice data hclean x v‖ ≤
          (1 + delta) * ‖u - v‖) ∧
      (∀ u ∈ cell,
        |inverseTangentSliceMetricJacobian data hclean x u - 1| < delta) := by
  rcases exists_compact_borel_inverseTangentSlice_area_cell
      data hclean howner alpha hx target_to_ambient delta hdelta with
    ⟨K, cell, hcompact, hmeas, hlip, hinj, howned, hrem, hjacobian⟩
  refine ⟨K, cell, hcompact, hmeas, hlip, hinj, howned, by linarith, ?_, ?_, ?_, hjacobian⟩
  · intro u hu
    exact inverseTangentSliceMetricJacobian_pos_of_window data hclean x u delta hdelta_lt_one
      (hjacobian u hu)
  · exact lower_secant_of_inverseTangentSlice_remainder data hclean x delta cell hrem
  · exact upper_secant_of_inverseTangentSlice_remainder data hclean x delta cell hrem

/-- On the same certified product cell, the fixed-level slice has exactly the
literal owned stratum portion as its image.  Unlike the preceding one-sided
ownership result, this equality is suitable for an eventual cellwise
Hausdorff integral: it is derived from the existing product-cell recognition
equivalence and does not posit a new fibre parametrisation. -/
theorem exists_owned_inverseTangentSlice_image_cell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    [MeasurableSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [BorelSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [MeasurableSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    [BorelSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)] :
    ∃ K : ℝ≥0, ∃ rho : ℝ, 0 < rho ∧
      let chart := rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x
      let tangentCell := Metric.closedBall (chart x).2 rho
      let productCell := Metric.closedBall (chart x).1 rho ×ˢ tangentCell
      IsCompact tangentCell ∧ MeasurableSet tangentCell ∧
      LipschitzOnWith K (inverseTangentSlice data hclean x) tangentCell ∧
      Set.InjOn (inverseTangentSlice data hclean x) tangentCell ∧
      MeasurableSet ((inverseTangentSlice data hclean x) '' tangentCell) ∧
      (inverseTangentSlice data hclean x) '' tangentCell =
        data.stratum alpha ∩ chart.symm '' productCell := by
  rcases exists_compact_lipschitz_owned_inverseProductSubcell
    data hclean howner alpha hx with
    ⟨K, rho, hrho, htarget, _hcompact, _hmeas, hlip, hslice⟩
  let chart := rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  let tangentCell := Metric.closedBall (chart x).2 rho
  let productCell := Metric.closedBall (chart x).1 rho ×ˢ tangentCell
  have hmaps : Set.MapsTo (Prod.mk (chart x).1) tangentCell productCell := by
    intro u hu
    exact ⟨Metric.mem_closedBall_self hrho.le, hu⟩
  have hbase : (chart x).1 = derivativeRangeProjection
      (fderiv ℝ data.forward x) (data.forward x) := by
    rw [rankSelectedOrthogonalProductChart_fst]
  refine ⟨K, rho, hrho, isCompact_closedBall _ _, Metric.isClosed_closedBall.measurableSet,
    ?_, ?_, ?_, ?_⟩
  · have hcomp := hlip.comp (LipschitzWith.prodMk_left (chart x).1).lipschitzOnWith hmaps
    change LipschitzOnWith K (fun u => chart.symm ((chart x).1, u)) tangentCell
    simpa [Function.comp_def, chart, tangentCell, productCell] using hcomp
  · intro u hu v hv huv
    have hu_target : ((chart x).1, u) ∈ chart.target := htarget (hmaps hu)
    have hv_target : ((chart x).1, v) ∈ chart.target := htarget (hmaps hv)
    have hpairs : ((chart x).1, u) = ((chart x).1, v) := by
      apply chart.symm.injOn hu_target hv_target
      change chart.symm ((chart x).1, u) = chart.symm ((chart x).1, v) at huv
      exact huv
    exact congrArg Prod.snd hpairs
  · have hslice_lip : LipschitzOnWith K (inverseTangentSlice data hclean x) tangentCell := by
      have hcomp := hlip.comp (LipschitzWith.prodMk_left (chart x).1).lipschitzOnWith hmaps
      change LipschitzOnWith K (fun u => chart.symm ((chart x).1, u)) tangentCell
      simpa [Function.comp_def, chart, tangentCell, productCell] using hcomp
    have hslice_inj : Set.InjOn (inverseTangentSlice data hclean x) tangentCell := by
      intro u hu v hv huv
      have hu_target : ((chart x).1, u) ∈ chart.target := htarget (hmaps hu)
      have hv_target : ((chart x).1, v) ∈ chart.target := htarget (hmaps hv)
      have hpairs : ((chart x).1, u) = ((chart x).1, v) := by
        apply chart.symm.injOn hu_target hv_target
        change chart.symm ((chart x).1, u) = chart.symm ((chart x).1, v) at huv
        exact huv
      exact congrArg Prod.snd hpairs
    exact Metric.isClosed_closedBall.measurableSet.image_of_continuousOn_injOn
      hslice_lip.continuousOn hslice_inj
  · ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨?_, ⟨((chart x).1, u), hmaps hu, rfl⟩⟩
      have hs := (hslice ((chart x).1, u) (hmaps hu)).mpr (by simp [hbase])
      change chart.symm ((chart x).1, u) ∈ data.stratum alpha
      exact hs
    · rintro ⟨hy, q, hq, rfl⟩
      have hqfst : q.1 = (chart x).1 := by
        have hq_deriv := (hslice q hq).mp hy
        rw [hbase]
        exact hq_deriv
      refine ⟨q.2, hq.2, ?_⟩
      change chart.symm ((chart x).1, q.2) = chart.symm q
      congr 1
      exact Prod.ext hqfst.symm rfl

end
end VPSP.P2NSRSFixedLevelSlice

#print axioms VPSP.P2NSRSFixedLevelSlice.exists_compact_lipschitz_owned_inverseTangentSlice
#print axioms VPSP.P2NSRSFixedLevelSlice.exists_compact_borel_inverseTangentSlice_metric_cell
#print axioms VPSP.P2NSRSFixedLevelSlice.exists_owned_inverseTangentSlice_image_cell
#print axioms VPSP.P2NSRSFixedLevelSlice.contDiffAt_inverseTangentSlice
#print axioms VPSP.P2NSRSFixedLevelSlice.exists_owned_c1_inverseTangentSlice_ball
#print axioms VPSP.P2NSRSFixedLevelSlice.hasStrictFDerivAt_inverseTangentSlice
#print axioms VPSP.P2NSRSFixedLevelSlice.exists_closedBall_inverseTangentSlice_remainder
#print axioms VPSP.P2NSRSFixedLevelSlice.lower_secant_of_inverseTangentSlice_remainder
#print axioms VPSP.P2NSRSFixedLevelSlice.upper_secant_of_inverseTangentSlice_remainder
#print axioms VPSP.P2NSRSFixedLevelSlice.hasFDerivAt_inverseTangentSlice
#print axioms VPSP.P2NSRSFixedLevelSlice.rankSelectedOrthogonalProductChart_symm_derivative_apply_tangent
#print axioms VPSP.P2NSRSFixedLevelSlice.fderiv_inverseTangentSlice_apply_eq_tangent
#print axioms VPSP.P2NSRSFixedLevelSlice.norm_fderiv_inverseTangentSlice_apply
#print axioms VPSP.P2NSRSFixedLevelSlice.inverseTangentSliceMetricJacobian_base_eq_one
#print axioms VPSP.P2NSRSFixedLevelSlice.inverseTangentSliceMetricJacobian_eq_sqrt_gram
#print axioms VPSP.P2NSRSFixedLevelSlice.inverseTangentSliceMetricJacobian_bounds_of_window
#print axioms VPSP.P2NSRSFixedLevelSlice.inverseTangentSliceMetricJacobian_pos_of_window
#print axioms VPSP.P2NSRSFixedLevelSlice.exists_owned_continuousOn_fderiv_inverseTangentSlice_ball
#print axioms VPSP.P2NSRSFixedLevelSlice.exists_owned_continuousOn_inverseTangentSliceMetricJacobian_ball
#print axioms VPSP.P2NSRSFixedLevelSlice.exists_owned_closedBall_inverseTangentSliceMetricJacobian_window
#print axioms VPSP.P2NSRSFixedLevelSlice.exists_owned_closedBall_inverseTangentSliceMetricJacobian_continuous_window
#print axioms VPSP.P2NSRSFixedLevelSlice.exists_compact_borel_inverseTangentSlice_area_cell
#print axioms VPSP.P2NSRSFixedLevelSlice.exists_compact_borel_inverseTangentSlice_biLipschitz_area_cell
#print axioms VPSP.P2NSRSFixedLevelSlice.exists_neighborhood_lipschitzOnWith_inverseTangentSlice
#print axioms VPSP.P2NSRSFixedLevelSlice.rankSelectedOrthogonalProductChart_symm_derivative_apply_block
#print axioms VPSP.P2NSRSFixedLevelSlice.euclideanRankSelectedProductDerivativeEquiv_symm_apply_block
#print axioms VPSP.P2NSRSFixedLevelSlice.sq_norm_euclideanRankSelectedProductDerivativeEquiv_symm_apply_block
