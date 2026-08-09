import Research.NoiseSelectedRectification.P1CleanStratumProductTube
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Strict differential of the rank-selected local product tube

The rank-selected product chart already gives a local *topological* tube once
the original-fibre recognition data have been supplied.  A later
change-of-variables argument also needs the differential of its inverse at
the base point.  This file proves that fact directly from Mathlib's strict
inverse-function theorem.

The result is deliberately local.  It does not manufacture a smooth normal
bundle on a whole clean stratum, a uniform tube radius, or a coarea formula.
What it does settle is the algebraic normal block that any supplied smooth
tube must agree with at its base point: the inverse chart sends
`(DF(x)|_N n, 0)` back to the literal normal vector `n`.
-/

namespace VPSP.P1RankSelectedInverseTubeDifferential

open Filter Topology Set
open scoped NNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1CleanStratumLocalRecognition
open VPSP.P1CleanStratumProductTube

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The literal coordinate map underlying the rank-selected product chart.
Naming it separately makes the strict inverse-function theorem applicable
without treating an `OpenPartialHomeomorph` as differentiable data by fiat. -/
def rankSelectedProductCoordinate
    (f : E → F) (_hf : ContDiff ℝ 1 f) (x : E) :
    E → ((fderiv ℝ f x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :=
  fun z => (derivativeRangeResidual f x z,
    orthogonalKernelCoordinate (fderiv ℝ (derivativeRangeResidual f x) x) (z - x))

omit [FiniteDimensional ℝ F] in
/-- The named coordinate map is pointwise the actual rank-selected IFT chart,
not a parallel parametrization. -/
theorem rankSelectedProductCoordinate_eq_chart
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    rankSelectedProductCoordinate f hf x = rankSelectedOrthogonalProductChart f hf x := by
  funext z
  apply Prod.ext
  · exact (rankSelectedOrthogonalProductChart_fst f hf x z).symm
  · exact (rankSelectedOrthogonalProductChart_snd f hf x z).symm

omit [FiniteDimensional ℝ F] in
/-- Its strict derivative is the explicit product equivalence already built
from the true normal derivative and orthogonal tangent projection. -/
theorem hasStrictFDerivAt_rankSelectedProductCoordinate
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    HasStrictFDerivAt (rankSelectedProductCoordinate f hf x)
      (rankSelectedOrthogonalProductDerivativeEquiv f hf x).toContinuousLinearMap x := by
  change HasStrictFDerivAt
    (fun z => (derivativeRangeResidual f x z,
      orthogonalKernelCoordinate (fderiv ℝ (derivativeRangeResidual f x) x) (z - x)))
    (rankSelectedOrthogonalProductDerivativeEquiv f hf x).toContinuousLinearMap x
  exact hasStrictFDerivAt_rankSelectedOrthogonalProductCoordinate_with_equiv f hf x

omit [FiniteDimensional ℝ F] in
/-- The literal rank-selected product coordinate is `C¹` at its base point.
This is stronger than merely having a strict derivative and is what permits
the inverse-function theorem to transfer the same local regularity to the
actual inverse chart. -/
theorem contDiffAt_rankSelectedProductCoordinate
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    ContDiffAt ℝ 1 (rankSelectedProductCoordinate f hf x) x := by
  change ContDiffAt ℝ 1
    (fun z => (derivativeRangeResidual f x z,
      orthogonalKernelCoordinate (fderiv ℝ (derivativeRangeResidual f x) x) (z - x))) x
  apply ContDiffAt.prodMk
  · exact (contDiff_derivativeRangeResidual f hf x).contDiffAt
  · have hnormal : ContDiff ℝ 1 (fun z : E =>
        orthogonalKernelCoordinate (fderiv ℝ (derivativeRangeResidual f x) x) (z - x)) := by
      convert
        ((orthogonalKernelCoordinate (fderiv ℝ (derivativeRangeResidual f x) x)).contDiff.comp
          (contDiff_id.sub contDiff_const)) using 1
      ext z
      rfl
    exact hnormal.contDiffAt

/-- The strict-IFT local inverse of the literal product coordinate.  The
following theorem identifies this germ with the inverse of the existing
product chart, so no second tube is introduced. -/
noncomputable def rankSelectedProductCoordinateLocalInverse
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    ((fderiv ℝ f x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) → E :=
  (hasStrictFDerivAt_rankSelectedProductCoordinate f hf x).localInverse
    (rankSelectedProductCoordinate f hf x)
    (rankSelectedOrthogonalProductDerivativeEquiv f hf x) x

omit [FiniteDimensional ℝ F] in
/-- The strict local inverse and the existing rank-selected chart inverse
agree as germs at the base coordinate.  This is the interface that upgrades
the previously topological product tube to a genuinely differentiable local
parametrization. -/
theorem eventuallyEq_rankSelectedProductCoordinateLocalInverse_chart_symm
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    rankSelectedProductCoordinateLocalInverse f hf x =ᶠ[
      𝓝 (rankSelectedProductCoordinate f hf x x)]
      (rankSelectedOrthogonalProductChart f hf x).symm := by
  let chart := rankSelectedOrthogonalProductChart f hf x
  have hx : x ∈ chart.source :=
    mem_rankSelectedOrthogonalProductChart_source f hf x
  have hleft : ∀ᶠ z in 𝓝 x,
      chart.symm (rankSelectedProductCoordinate f hf x z) = z := by
    filter_upwards [chart.eventually_left_inverse hx] with z hz
    rw [rankSelectedProductCoordinate_eq_chart f hf x]
    exact hz
  have hunique :=
    (hasStrictFDerivAt_rankSelectedProductCoordinate f hf x).localInverse_unique hleft
  simpa [rankSelectedProductCoordinateLocalInverse] using Filter.EventuallyEq.symm hunique

omit [FiniteDimensional ℝ F] in
/-- **Differentiable local product tube.**  The inverse of the actual
rank-selected chart has strict derivative equal to the inverse of the literal
normal--tangent product equivalence.  No smooth-frame or tubular-neighbourhood
existence theorem is assumed here. -/
theorem hasStrictFDerivAt_rankSelectedOrthogonalProductChart_symm
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    HasStrictFDerivAt (rankSelectedOrthogonalProductChart f hf x).symm
      ((rankSelectedOrthogonalProductDerivativeEquiv f hf x).symm).toContinuousLinearMap
      (rankSelectedOrthogonalProductChart f hf x x) := by
  have hinverse :=
    (hasStrictFDerivAt_rankSelectedProductCoordinate f hf x).to_localInverse
  have heq := eventuallyEq_rankSelectedProductCoordinateLocalInverse_chart_symm f hf x
  rw [← rankSelectedProductCoordinate_eq_chart f hf x]
  simpa [rankSelectedProductCoordinateLocalInverse] using
    hinverse.congr_of_eventuallyEq heq

omit [FiniteDimensional ℝ F] in
/-- The actual inverse of the rank-selected IFT chart is `C¹` at its base
coordinate.  The proof uses the differentiable inverse-function theorem and
then identifies its local inverse with the existing chart inverse, so this is
not a regularity claim about an unrelated auxiliary parametrization. -/
theorem contDiffAt_rankSelectedOrthogonalProductChart_symm
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    ContDiffAt ℝ 1 (rankSelectedOrthogonalProductChart f hf x).symm
      (rankSelectedOrthogonalProductChart f hf x x) := by
  have hcoordinate := contDiffAt_rankSelectedProductCoordinate f hf x
  have hderivative : HasFDerivAt (rankSelectedProductCoordinate f hf x)
      (rankSelectedOrthogonalProductDerivativeEquiv f hf x).toContinuousLinearMap x :=
    (hasStrictFDerivAt_rankSelectedProductCoordinate f hf x).hasFDerivAt
  have hinverse := hcoordinate.to_localInverse hderivative one_ne_zero
  have hstrict := hcoordinate.hasStrictFDerivAt' hderivative one_ne_zero
  let chart := rankSelectedOrthogonalProductChart f hf x
  have hx : x ∈ chart.source :=
    mem_rankSelectedOrthogonalProductChart_source f hf x
  have hleft : ∀ᶠ z in 𝓝 x,
      chart.symm (rankSelectedProductCoordinate f hf x z) = z := by
    filter_upwards [chart.eventually_left_inverse hx] with z hz
    rw [rankSelectedProductCoordinate_eq_chart f hf x]
    exact hz
  have hunique := hstrict.localInverse_unique hleft
  rw [← rankSelectedProductCoordinate_eq_chart f hf x]
  apply hinverse.congr_of_eventuallyEq
  change chart.symm =ᶠ[𝓝 (rankSelectedProductCoordinate f hf x x)] _
  filter_upwards [hunique] with y hy
  exact hy

omit [FiniteDimensional ℝ F] in
/-- The actual rank-selected chart inverse has a derived Lipschitz germ at
its base product coordinate.  This is a direct consequence of the strict IFT
regularity already proved above; no smooth normal frame and no auxiliary tube
map is inserted.  The result is deliberately a local metric statement, not a
coarea theorem. -/
theorem exists_lipschitzOnWith_rankSelectedOrthogonalProductChart_symm
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    ∃ K : ℝ≥0, ∃ r : ℝ, 0 < r ∧
      LipschitzOnWith K (rankSelectedOrthogonalProductChart f hf x).symm
        (Metric.ball (rankSelectedOrthogonalProductChart f hf x x) r) := by
  rcases ContDiffAt.exists_lipschitzOnWith
      (contDiffAt_rankSelectedOrthogonalProductChart_symm f hf x) with
    ⟨K, t, ht, hK⟩
  rcases Metric.mem_nhds_iff.mp ht with ⟨r, hr, hball⟩
  exact ⟨K, r, hr, hK.mono hball⟩

omit [FiniteDimensional ℝ F] in
/-- The inverse Lipschitz germ can be chosen inside the actual target of the
same partial homeomorphism.  Thus downstream normal-coordinate work has one
named open ball on which the inverse is both metrically controlled and a
genuine chart inverse; it is not an arbitrary globally-defined extension of
`chart.symm`. -/
theorem exists_lipschitzOnWith_rankSelectedOrthogonalProductChart_symm_on_target_ball
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    ∃ K : ℝ≥0, ∃ r : ℝ, 0 < r ∧
      Metric.ball (rankSelectedOrthogonalProductChart f hf x x) r ⊆
        (rankSelectedOrthogonalProductChart f hf x).target ∧
      LipschitzOnWith K (rankSelectedOrthogonalProductChart f hf x).symm
        (Metric.ball (rankSelectedOrthogonalProductChart f hf x x) r) := by
  let chart := rankSelectedOrthogonalProductChart f hf x
  rcases exists_lipschitzOnWith_rankSelectedOrthogonalProductChart_symm f hf x with
    ⟨K, r_lip, hr_lip, h_lip⟩
  have hx_source : x ∈ chart.source := mem_rankSelectedOrthogonalProductChart_source f hf x
  have hx_target : chart x ∈ chart.target := chart.map_source hx_source
  have htarget_nhds : chart.target ∈ 𝓝 (chart x) :=
    chart.open_target.mem_nhds hx_target
  rcases Metric.mem_nhds_iff.mp htarget_nhds with ⟨r_target, hr_target, htarget_ball⟩
  let r : ℝ := min r_lip r_target
  have hr : 0 < r := lt_min hr_lip hr_target
  have hr_lip_le : r ≤ r_lip := min_le_left _ _
  have hr_target_le : r ≤ r_target := min_le_right _ _
  refine ⟨K, r, hr, ?_, ?_⟩
  · intro q hq
    exact htarget_ball (Metric.ball_subset_ball hr_target_le hq)
  · exact h_lip.mono (Metric.ball_subset_ball hr_lip_le)

omit [FiniteDimensional ℝ F] in
/-- The valid inverse target ball is literally a product of equal-radius
range and kernel balls.  This turns the local inverse chart into a genuine
product-coordinate neighbourhood without choosing a second parametrization;
the equality is the product metric identity, not an added tube hypothesis. -/
theorem exists_lipschitzOnWith_rankSelectedOrthogonalProductChart_symm_on_target_product_ball
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    ∃ K : ℝ≥0, ∃ r : ℝ, 0 < r ∧
      (Metric.ball (rankSelectedOrthogonalProductChart f hf x x).1 r ×ˢ
        Metric.ball (rankSelectedOrthogonalProductChart f hf x x).2 r) ⊆
          (rankSelectedOrthogonalProductChart f hf x).target ∧
      LipschitzOnWith K (rankSelectedOrthogonalProductChart f hf x).symm
        (Metric.ball (rankSelectedOrthogonalProductChart f hf x x).1 r ×ˢ
          Metric.ball (rankSelectedOrthogonalProductChart f hf x x).2 r) := by
  rcases exists_lipschitzOnWith_rankSelectedOrthogonalProductChart_symm_on_target_ball f hf x with
    ⟨K, r, hr, htarget, h_lip⟩
  rw [← ball_prod_same] at htarget h_lip
  exact ⟨K, r, hr, htarget, h_lip⟩

omit [FiniteDimensional ℝ F] in
/-- The derived inverse product ball has a strictly smaller compact product
subcell, still in the literal chart target and carrying the same Lipschitz
bound.  This closes all local metric/topological preconditions of the
Euclidean coarea formula for the inverse chart; it does not assert the
Hausdorff disintegration conclusion of that formula. -/
theorem exists_compact_lipschitz_rankSelectedOrthogonalProductChart_symm_subcell
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    [MeasurableSpace ((fderiv ℝ f x).toLinearMap.range)]
    [BorelSpace ((fderiv ℝ f x).toLinearMap.range)]
    [MeasurableSpace ((fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)]
    [BorelSpace ((fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)] :
    ∃ K : ℝ≥0, ∃ rho : ℝ, 0 < rho ∧
      (Metric.closedBall (rankSelectedOrthogonalProductChart f hf x x).1 rho ×ˢ
        Metric.closedBall (rankSelectedOrthogonalProductChart f hf x x).2 rho) ⊆
          (rankSelectedOrthogonalProductChart f hf x).target ∧
      IsCompact
        (Metric.closedBall (rankSelectedOrthogonalProductChart f hf x x).1 rho ×ˢ
          Metric.closedBall (rankSelectedOrthogonalProductChart f hf x x).2 rho) ∧
      MeasurableSet
        (Metric.closedBall (rankSelectedOrthogonalProductChart f hf x x).1 rho ×ˢ
          Metric.closedBall (rankSelectedOrthogonalProductChart f hf x x).2 rho) ∧
      LipschitzOnWith K (rankSelectedOrthogonalProductChart f hf x).symm
        (Metric.closedBall (rankSelectedOrthogonalProductChart f hf x x).1 rho ×ˢ
          Metric.closedBall (rankSelectedOrthogonalProductChart f hf x x).2 rho) := by
  rcases exists_lipschitzOnWith_rankSelectedOrthogonalProductChart_symm_on_target_product_ball
      f hf x with ⟨K, r, hr, htarget, h_lip⟩
  let rho : ℝ := r / 2
  have hrho : 0 < rho := by
    dsimp [rho]
    linarith
  have hrho_lt : rho < r := by
    dsimp [rho]
    linarith
  have hsub : Metric.closedBall (rankSelectedOrthogonalProductChart f hf x x) rho ⊆
      Metric.ball (rankSelectedOrthogonalProductChart f hf x x) r :=
    Metric.closedBall_subset_ball hrho_lt
  have htarget_closed : Metric.closedBall (rankSelectedOrthogonalProductChart f hf x x) rho ⊆
      (rankSelectedOrthogonalProductChart f hf x).target := by
    rw [ball_prod_same] at htarget
    exact hsub.trans htarget
  have hcompact : IsCompact
      (Metric.closedBall (rankSelectedOrthogonalProductChart f hf x x) rho) :=
    isCompact_closedBall _ _
  have hmeas : MeasurableSet
      (Metric.closedBall (rankSelectedOrthogonalProductChart f hf x x) rho) :=
    Metric.isClosed_closedBall.measurableSet
  have h_lip_closed : LipschitzOnWith K (rankSelectedOrthogonalProductChart f hf x).symm
      (Metric.closedBall (rankSelectedOrthogonalProductChart f hf x x) rho) :=
    by
      rw [ball_prod_same] at h_lip
      exact h_lip.mono hsub
  rw [← closedBall_prod_same] at htarget_closed hcompact hmeas h_lip_closed
  exact ⟨K, rho, hrho, htarget_closed, hcompact, hmeas, h_lip_closed⟩

omit [FiniteDimensional ℝ F] in
/-- On a true intrinsic normal vector, the inverse product tube has the
correct base differential: feed it the genuine range-selected normal block
and it returns that vector.  This is the exact non-arbitrary normal-block
identity required before any Jacobian/coarea estimate can be attached. -/
theorem rankSelectedOrthogonalProductChart_symm_derivative_apply_normal
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (n : submersionNormalSpace f x) :
    (rankSelectedOrthogonalProductDerivativeEquiv f hf x).symm
        (rankSelectedNormalRestriction f x n, 0) = n := by
  rw [← rankSelectedOrthogonalProductDerivative_apply_originalNormal f hf x n]
  exact (rankSelectedOrthogonalProductDerivativeEquiv f hf x).symm_apply_apply n

end

end VPSP.P1RankSelectedInverseTubeDifferential

#print axioms VPSP.P1RankSelectedInverseTubeDifferential.rankSelectedProductCoordinate_eq_chart
#print axioms VPSP.P1RankSelectedInverseTubeDifferential.hasStrictFDerivAt_rankSelectedProductCoordinate
#print axioms VPSP.P1RankSelectedInverseTubeDifferential.eventuallyEq_rankSelectedProductCoordinateLocalInverse_chart_symm
#print axioms VPSP.P1RankSelectedInverseTubeDifferential.hasStrictFDerivAt_rankSelectedOrthogonalProductChart_symm
#print axioms VPSP.P1RankSelectedInverseTubeDifferential.contDiffAt_rankSelectedProductCoordinate
#print axioms VPSP.P1RankSelectedInverseTubeDifferential.contDiffAt_rankSelectedOrthogonalProductChart_symm
#print axioms VPSP.P1RankSelectedInverseTubeDifferential.exists_lipschitzOnWith_rankSelectedOrthogonalProductChart_symm
#print axioms VPSP.P1RankSelectedInverseTubeDifferential.exists_lipschitzOnWith_rankSelectedOrthogonalProductChart_symm_on_target_ball
#print axioms VPSP.P1RankSelectedInverseTubeDifferential.exists_lipschitzOnWith_rankSelectedOrthogonalProductChart_symm_on_target_product_ball
#print axioms VPSP.P1RankSelectedInverseTubeDifferential.exists_compact_lipschitz_rankSelectedOrthogonalProductChart_symm_subcell
#print axioms VPSP.P1RankSelectedInverseTubeDifferential.rankSelectedOrthogonalProductChart_symm_derivative_apply_normal
