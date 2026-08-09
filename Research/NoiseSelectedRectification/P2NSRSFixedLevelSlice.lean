import Research.NoiseSelectedRectification.P2NSRSInverseProductOwnership
import Research.NoiseSelectedRectification.P2StrictDerivativeMetricCell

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
#print axioms VPSP.P2NSRSFixedLevelSlice.exists_owned_inverseTangentSlice_image_cell
#print axioms VPSP.P2NSRSFixedLevelSlice.contDiffAt_inverseTangentSlice
#print axioms VPSP.P2NSRSFixedLevelSlice.hasStrictFDerivAt_inverseTangentSlice
#print axioms VPSP.P2NSRSFixedLevelSlice.hasFDerivAt_inverseTangentSlice
#print axioms VPSP.P2NSRSFixedLevelSlice.rankSelectedOrthogonalProductChart_symm_derivative_apply_tangent
#print axioms VPSP.P2NSRSFixedLevelSlice.fderiv_inverseTangentSlice_apply_eq_tangent
#print axioms VPSP.P2NSRSFixedLevelSlice.norm_fderiv_inverseTangentSlice_apply
#print axioms VPSP.P2NSRSFixedLevelSlice.exists_neighborhood_lipschitzOnWith_inverseTangentSlice
#print axioms VPSP.P2NSRSFixedLevelSlice.rankSelectedOrthogonalProductChart_symm_derivative_apply_block
