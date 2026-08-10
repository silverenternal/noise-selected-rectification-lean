import Research.NoiseSelectedRectification.P1RankSelectedInverseTubeDifferential
import Research.NoiseSelectedRectification.P1RankSelectedProductCoV
import Mathlib.Analysis.Calculus.VectorField

/-!
# Certified regularity for rank-selected product coordinates

The rank-selected chart is an actual nonlinear coordinate map, not merely an
`OpenPartialHomeomorph` returned by the implicit-function theorem.  This file
records its global `C¹` regularity and feeds its genuine Fréchet derivative
directly into the square-chart change-of-variables theorem.

This closes one specific gap in the local COV chain: downstream uses no longer
need to *supply* a differentiability field for the rank-selected coordinate.
It does not create the missing clean-fibre-to-original-fibre bridge, a smooth
normal frame, a tube radius, or a nonlinear Hausdorff-coarea theorem.
-/

namespace VPSP.P1RankSelectedProductChartRegularity

open Filter MeasureTheory Set Topology
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1ProjectedFibreCompatibility
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1CleanStratumLocalRecognition
open VPSP.P1CleanFullFibreParametrization
open VPSP.P1RankSelectedInverseTubeDifferential
open VPSP.P1RankSelectedProductCoV

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- The literal rank-selected coordinate is globally `C¹`; the normal
projection is frozen at the selected base point, while the residual remains
the true nonlinear projected residual. -/
theorem contDiff_rankSelectedProductCoordinate
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    ContDiff ℝ 1 (rankSelectedProductCoordinate f hf x) := by
  change ContDiff ℝ 1
    (fun z => (derivativeRangeResidual f x z,
      orthogonalKernelCoordinate (fderiv ℝ (derivativeRangeResidual f x) x) (z - x)))
  apply ContDiff.prodMk
  · exact contDiff_derivativeRangeResidual f hf x
  · have hnormal : ContDiff ℝ 1 (fun z : E =>
        orthogonalKernelCoordinate (fderiv ℝ (derivativeRangeResidual f x) x) (z - x)) := by
      convert
        ((orthogonalKernelCoordinate (fderiv ℝ (derivativeRangeResidual f x) x)).contDiff.comp
          (contDiff_id.sub contDiff_const)) using 1
      ext z
      rfl
    exact hnormal

omit [FiniteDimensional ℝ F] in
/-- The genuine derivative of the literal rank-selected coordinate at an
arbitrary point.  Only the first block changes with the nonlinear residual;
the tangent coordinate has its exact frozen orthogonal-projection derivative. -/
theorem hasFDerivAt_rankSelectedProductCoordinate_at
    (f : E → F) (hf : ContDiff ℝ 1 f) (x z : E) :
    HasFDerivAt (rankSelectedProductCoordinate f hf x)
      ((fderiv ℝ (derivativeRangeResidual f x) z).prod
        (orthogonalKernelCoordinate (fderiv ℝ (derivativeRangeResidual f x) x))) z := by
  change HasFDerivAt
    (fun w => (derivativeRangeResidual f x w,
      orthogonalKernelCoordinate (fderiv ℝ (derivativeRangeResidual f x) x) (w - x)))
    ((fderiv ℝ (derivativeRangeResidual f x) z).prod
      (orthogonalKernelCoordinate (fderiv ℝ (derivativeRangeResidual f x) x))) z
  apply HasFDerivAt.prodMk
  · exact ((contDiff_derivativeRangeResidual f hf x).differentiable one_ne_zero z).hasFDerivAt
  · exact (orthogonalKernelCoordinate (fderiv ℝ (derivativeRangeResidual f x) x)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const x)

omit [FiniteDimensional ℝ F] in
/-- An exact `fderiv` formula for the rank-selected chart coordinate. -/
theorem fderiv_rankSelectedProductCoordinate
    (f : E → F) (hf : ContDiff ℝ 1 f) (x z : E) :
    fderiv ℝ (rankSelectedProductCoordinate f hf x) z =
      (fderiv ℝ (derivativeRangeResidual f x) z).prod
        (orthogonalKernelCoordinate (fderiv ℝ (derivativeRangeResidual f x) x)) :=
  (hasFDerivAt_rankSelectedProductCoordinate_at f hf x z).fderiv

omit [FiniteDimensional ℝ F] in
/-- The base derivative of the ambientized product chart is itself a genuine
continuous linear equivalence.  This is the square-coordinate object whose
determinant is later controlled by a normal-tube argument. -/
noncomputable def ambientizedRankSelectedProductDerivativeEquiv
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (target_to_ambient :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) ≃L[ℝ] E) :
    E ≃L[ℝ] E :=
  (rankSelectedOrthogonalProductDerivativeEquiv f hf x).trans target_to_ambient

omit [FiniteDimensional ℝ F] in
/-- Exact base derivative of the actual ambientized chart. -/
theorem fderiv_ambientizedRankSelectedProductChart_base
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (target_to_ambient :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) ≃L[ℝ] E) :
    fderiv ℝ (ambientizedRankSelectedProductChart f hf x target_to_ambient) x =
      (ambientizedRankSelectedProductDerivativeEquiv f hf x target_to_ambient).toContinuousLinearMap := by
  change fderiv ℝ (fun z =>
    target_to_ambient (rankSelectedOrthogonalProductChart f hf x z)) x = _
  rw [← rankSelectedProductCoordinate_eq_chart f hf x]
  exact
    (target_to_ambient.hasFDerivAt.comp x
      (hasStrictFDerivAt_rankSelectedProductCoordinate f hf x).hasFDerivAt).fderiv

variable [MeasureSpace E] [BorelSpace E]
  [hvolume : Measure.IsAddHaarMeasure (volume : Measure E)]

omit [MeasureSpace E] [BorelSpace E] hvolume [FiniteDimensional ℝ F] in
/-- Ambientizing the genuine rank-selected coordinate preserves global `C¹`
regularity.  This provides the differentiability side of square COV without
introducing an independently supplied derivative field. -/
theorem contDiff_ambientizedRankSelectedProductChart
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (target_to_ambient :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) ≃L[ℝ] E) :
    ContDiff ℝ 1 (ambientizedRankSelectedProductChart f hf x target_to_ambient) := by
  change ContDiff ℝ 1 (fun z =>
    target_to_ambient (rankSelectedOrthogonalProductChart f hf x z))
  rw [← rankSelectedProductCoordinate_eq_chart f hf x]
  exact target_to_ambient.contDiff.comp (contDiff_rankSelectedProductCoordinate f hf x)

omit [MeasureSpace E] [BorelSpace E] hvolume [FiniteDimensional ℝ F] in
/-- Higher regularity propagates through the literal rank-selected coordinate:
for a `C²` residual, this coordinate is itself `C²`.  This is the analytic
input needed to control a neighbourhood-wise inverse Jacobian field. -/
theorem contDiff_two_rankSelectedProductCoordinate
    (f : E → F) (hf : ContDiff ℝ 2 f) (x : E) :
    ContDiff ℝ 2 (rankSelectedProductCoordinate f (hf.of_le (by norm_num)) x) := by
  change ContDiff ℝ 2
    (fun z => (derivativeRangeResidual f x z,
      orthogonalKernelCoordinate
        (fderiv ℝ (derivativeRangeResidual f x) x) (z - x)))
  apply ContDiff.prodMk
  · exact ContDiff.continuousLinearMap_comp (derivativeRangeProjection (fderiv ℝ f x)) hf
  · have hnormal : ContDiff ℝ 2 (fun z : E =>
        orthogonalKernelCoordinate
          (fderiv ℝ (derivativeRangeResidual f x) x) (z - x)) := by
      convert
        ((orthogonalKernelCoordinate
          (fderiv ℝ (derivativeRangeResidual f x) x)).contDiff.comp
          (contDiff_id.sub contDiff_const)) using 1
      ext z
      rfl
    exact hnormal

omit [MeasureSpace E] [BorelSpace E] hvolume [FiniteDimensional ℝ F] in
/-- The actual ambientized square chart is `C²` when the nonlinear residual
is `C²`; this is not a regularity assertion for an auxiliary tube. -/
theorem contDiff_two_ambientizedRankSelectedProductChart
    (f : E → F) (hf : ContDiff ℝ 2 f) (x : E)
    (target_to_ambient :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) ≃L[ℝ] E) :
    ContDiff ℝ 2
      (ambientizedRankSelectedProductChart f (hf.of_le (by norm_num)) x target_to_ambient) := by
  change ContDiff ℝ 2 (fun z =>
    target_to_ambient (rankSelectedOrthogonalProductChart f (hf.of_le (by norm_num)) x z))
  rw [← rankSelectedProductCoordinate_eq_chart f (hf.of_le (by norm_num)) x]
  exact target_to_ambient.contDiff.comp (contDiff_two_rankSelectedProductCoordinate f hf x)

omit [MeasureSpace E] [BorelSpace E] hvolume [FiniteDimensional ℝ F] in
/-- A `C²` residual yields a local `C¹` field of genuine ambientized chart
derivatives and their inverses.  The field agrees with the literal `fderiv`
near the selected point; it is the precise analytic datum needed for local
Jacobian distortion estimates, without claiming a global normal bundle. -/
theorem exists_contDiffAt_ambientizedDerivativeEquiv_and_inverse
    (f : E → F) (hf : ContDiff ℝ 2 f) (x : E)
    (target_to_ambient :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) ≃L[ℝ] E) :
    ∃ N : E → (E ≃L[ℝ] E),
      ContDiffAt ℝ 1 (fun z => (N z : E →L[ℝ] E)) x ∧
      ContDiffAt ℝ 1 (fun z => ((N z).symm : E →L[ℝ] E)) x ∧
      (∀ᶠ z in 𝓝 x,
        N z = fderiv ℝ
          (ambientizedRankSelectedProductChart f (hf.of_le (by norm_num)) x target_to_ambient) z) := by
  rcases exists_continuousLinearEquiv_fderiv_symm_eq (x := x)
      (contDiff_two_ambientizedRankSelectedProductChart f hf x target_to_ambient).contDiffAt
      (by
        rw [fderiv_ambientizedRankSelectedProductChart_base
          f (hf.of_le (by norm_num)) x target_to_ambient]
        exact ContinuousLinearMap.isInvertible_equiv) with
    ⟨N, hN, hNsymm, hN_eq, _⟩
  exact ⟨N, hN, hNsymm, hN_eq⟩

omit [MeasureSpace E] [BorelSpace E] hvolume [FiniteDimensional ℝ F] in
/-- On some actual neighbourhood of the selected base point, the canonical
ambientized chart has nonzero determinant.  This is derived from the global
`C¹` field and the exact base equivalence, not assumed as a COV hypothesis. -/
theorem eventually_det_fderiv_ambientizedRankSelectedProductChart_ne_zero
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (target_to_ambient :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) ≃L[ℝ] E) :
    ∀ᶠ z in 𝓝 x,
      (fderiv ℝ (ambientizedRankSelectedProductChart f hf x target_to_ambient) z).det ≠ 0 := by
  have hbase :
      (fderiv ℝ (ambientizedRankSelectedProductChart f hf x target_to_ambient) x).det ≠ 0 := by
    rw [fderiv_ambientizedRankSelectedProductChart_base f hf x target_to_ambient]
    exact (ambientizedRankSelectedProductDerivativeEquiv f hf x target_to_ambient).toLinearEquiv.isUnit_det'.ne_zero
  have hcontinuous : Continuous (fun z : E =>
      (fderiv ℝ (ambientizedRankSelectedProductChart f hf x target_to_ambient) z).det) :=
    ContinuousLinearMap.continuous_det.comp
      ((contDiff_ambientizedRankSelectedProductChart f hf x target_to_ambient).continuous_fderiv one_ne_zero)
  exact hcontinuous.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hbase)

omit [MeasureSpace E] [BorelSpace E] hvolume [FiniteDimensional ℝ F] in
/-- A nonzero determinant of the *actual ambientized coordinate* at the
preimage of a target point upgrades the same rank-selected inverse chart to
`C¹` at that target point.  This is the missing pointwise bridge between a
source-side square-Jacobian certificate and regularity of the fixed inverse
chart; it does not replace the tangential metric-Jacobian calculation needed
for an area formula. -/
theorem contDiffAt_rankSelectedOrthogonalProductChart_symm_of_ambientDet_ne_zero
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (target_to_ambient :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) ≃L[ℝ] E)
    (y : ((fderiv ℝ f x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker))
    (hy : y ∈ (rankSelectedOrthogonalProductChart f hf x).target)
    (hdet : (fderiv ℝ (ambientizedRankSelectedProductChart f hf x target_to_ambient)
      ((rankSelectedOrthogonalProductChart f hf x).symm y)).det ≠ 0) :
    ContDiffAt ℝ 1 (rankSelectedOrthogonalProductChart f hf x).symm y := by
  let chart := rankSelectedOrthogonalProductChart f hf x
  let ambient := ambientizedRankSelectedProductChart f hf x target_to_ambient
  let z : E := chart.symm y
  let A : E →L[ℝ] E := fderiv ℝ ambient z
  have hunit_det : IsUnit A.toLinearMap.det :=
    isUnit_iff_ne_zero.mpr (by simpa [A, ambient, z, chart] using hdet)
  have hunit_lin : IsUnit A.toLinearMap :=
    (LinearMap.isUnit_iff_isUnit_det A.toLinearMap).mpr hunit_det
  have hunit : IsUnit A :=
    ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr hunit_lin
  have hbij : Function.Bijective A :=
    ContinuousLinearMap.isUnit_iff_bijective.mp hunit
  let eA : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have heA : eA.toContinuousLinearMap = A := by
    exact ContinuousLinearEquiv.coe_ofBijective A _ _
  have hA : HasFDerivAt ambient A z := by
    exact ((contDiff_ambientizedRankSelectedProductChart f hf x target_to_ambient).differentiable
      one_ne_zero z).hasFDerivAt
  have hchart : HasFDerivAt chart
      ((eA.trans target_to_ambient.symm).toContinuousLinearMap) z := by
    have h := target_to_ambient.symm.hasFDerivAt.comp z hA
    have hfun : chart = target_to_ambient.symm ∘ ambient := by
      funext w
      exact (target_coordinate_of_ambientizedRankSelectedProductChart f hf x w target_to_ambient).symm
    have hder : (eA.trans target_to_ambient.symm).toContinuousLinearMap =
        target_to_ambient.symm.toContinuousLinearMap.comp A := by
      rw [← heA]
      rfl
    rw [hfun, hder]
    exact h
  have hcoordinate : ContDiffAt ℝ 1 chart z := by
    rw [← rankSelectedProductCoordinate_eq_chart f hf x]
    exact (contDiff_rankSelectedProductCoordinate f hf x).contDiffAt
  exact chart.contDiffAt_symm hy hchart hcoordinate

omit [MeasureSpace E] [BorelSpace E] hvolume [FiniteDimensional ℝ F] in
/-- A concrete coordinate neighbourhood exists on which the actual
rank-selected IFT chart is defined and its ambientized Jacobian is nonzero.
This is a pointwise chart radius, not a uniform smooth normal tube along a
clean stratum. -/
theorem exists_pos_radius_ball_subset_rankSelectedChart_source_and_det_ne_zero
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (target_to_ambient :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) ≃L[ℝ] E) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆
      (rankSelectedOrthogonalProductChart f hf x).source ∩
        {z | (fderiv ℝ (ambientizedRankSelectedProductChart f hf x target_to_ambient) z).det ≠ 0} := by
  have hsource : (rankSelectedOrthogonalProductChart f hf x).source ∈ 𝓝 x :=
    (rankSelectedOrthogonalProductChart f hf x).open_source.mem_nhds
      (mem_rankSelectedOrthogonalProductChart_source f hf x)
  have hdet : {z | (fderiv ℝ (ambientizedRankSelectedProductChart f hf x target_to_ambient) z).det ≠ 0} ∈
      𝓝 x :=
    eventually_det_fderiv_ambientizedRankSelectedProductChart_ne_zero f hf x target_to_ambient
  exact Metric.mem_nhds_iff.mp (Filter.inter_mem hsource hdet)

omit [MeasureSpace E] [BorelSpace E] hvolume [FiniteDimensional ℝ F] in
/-- The canonical local COV cell has a strictly positive Jacobian lower bound,
not merely pointwise nonvanishing.  The constant is obtained from continuity
of the real derivative field, so it is a local analytic bound rather than a
formal inverse-function-theorem slogan. -/
theorem exists_pos_radius_det_lower_bound_on_rankSelectedChart
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (target_to_ambient :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) ≃L[ℝ] E) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      Metric.ball x r ⊆ (rankSelectedOrthogonalProductChart f hf x).source ∧
      ∀ z ∈ Metric.ball x r,
        c ≤ |(fderiv ℝ (ambientizedRankSelectedProductChart f hf x target_to_ambient) z).det| := by
  let D : E → ℝ := fun z =>
    (fderiv ℝ (ambientizedRankSelectedProductChart f hf x target_to_ambient) z).det
  have hbase : D x ≠ 0 := by
    dsimp [D]
    rw [fderiv_ambientizedRankSelectedProductChart_base f hf x target_to_ambient]
    exact (ambientizedRankSelectedProductDerivativeEquiv f hf x target_to_ambient).toLinearEquiv.isUnit_det'.ne_zero
  have habspos : 0 < |D x| := abs_pos.mpr hbase
  have hcontinuous : Continuous D := by
    exact ContinuousLinearMap.continuous_det.comp
      ((contDiff_ambientizedRankSelectedProductChart f hf x target_to_ambient).continuous_fderiv one_ne_zero)
  have hsource : (rankSelectedOrthogonalProductChart f hf x).source ∈ 𝓝 x :=
    (rankSelectedOrthogonalProductChart f hf x).open_source.mem_nhds
      (mem_rankSelectedOrthogonalProductChart_source f hf x)
  have hnear : {z | D z ∈ Metric.ball (D x) (|D x| / 2)} ∈ 𝓝 x :=
    hcontinuous.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds _ (by linarith))
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hsource hnear) with ⟨r, hr, hball⟩
  refine ⟨r, |D x| / 2, hr, (by linarith), ?_, ?_⟩
  · intro z hz
    exact (hball hz).1
  · intro z hz
    have hznear := (hball hz).2
    have hdiff : |D z - D x| < |D x| / 2 := by
      change |D z - D x| < |D x| / 2 at hznear
      exact hznear
    have htri : |D x| ≤ |D z| + |D z - D x| := by
      calc
        |D x| = |D z - (D z - D x)| := by ring_nf
        _ ≤ |D z| + |D z - D x| := by
          simpa [abs_sub_comm] using (abs_sub_le (D z) 0 (D z - D x))
    change |D x| / 2 ≤ |D z|
    linarith

omit [MeasureSpace E] [BorelSpace E] hvolume [FiniteDimensional ℝ F] in
/-- The concrete local full-fibre parametrization interface is sufficient to
produce a positive-radius `C¹` square-COV cell with the exact original-fibre
zero slice and a determinant lower bound.  This consumes real image-equality
data rather than assuming a compatibility predicate by name. -/
theorem exists_pos_radius_originalFibreC1COVCell
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : LocalCleanFullFibreData f x)
    (target_to_ambient :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) ≃L[ℝ] E) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      Metric.ball x r ⊆ (rankSelectedOrthogonalProductChart f hf x).source ∧
      (∀ z ∈ Metric.ball x r,
        c ≤ |(fderiv ℝ (ambientizedRankSelectedProductChart f hf x target_to_ambient) z).det|) ∧
      ∀ z ∈ Metric.ball x r,
        (z ∈ originalFibre f x ↔
          rankSelectedOrthogonalProductChart f hf x z ∈
            ({derivativeRangeProjection (fderiv ℝ f x) (f x)} ×ˢ Set.univ)) := by
  rcases LocalCleanFullFibreData.exists_local_rankSelectedOriginalFibreRecognition f hf x data
      with ⟨u, hu, husource, hrecognize⟩
  let D : E → ℝ := fun z =>
    (fderiv ℝ (ambientizedRankSelectedProductChart f hf x target_to_ambient) z).det
  have hbase : D x ≠ 0 := by
    dsimp [D]
    rw [fderiv_ambientizedRankSelectedProductChart_base f hf x target_to_ambient]
    exact (ambientizedRankSelectedProductDerivativeEquiv f hf x target_to_ambient).toLinearEquiv.isUnit_det'.ne_zero
  have habspos : 0 < |D x| := abs_pos.mpr hbase
  have hcontinuous : Continuous D := by
    exact ContinuousLinearMap.continuous_det.comp
      ((contDiff_ambientizedRankSelectedProductChart f hf x target_to_ambient).continuous_fderiv one_ne_zero)
  have hnear : {z | D z ∈ Metric.ball (D x) (|D x| / 2)} ∈ 𝓝 x :=
    hcontinuous.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds _ (by linarith))
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hu hnear) with ⟨r, hr, hball⟩
  refine ⟨r, |D x| / 2, hr, (by linarith), ?_, ?_, ?_⟩
  · intro z hz
    exact husource (hball hz).1
  · intro z hz
    have hznear := (hball hz).2
    change |D z - D x| < |D x| / 2 at hznear
    have htri : |D x| ≤ |D z| + |D z - D x| := by
      calc
        |D x| = |D z - (D z - D x)| := by ring_nf
        _ ≤ |D z| + |D z - D x| := by
          simpa [abs_sub_comm] using (abs_sub_le (D z) 0 (D z - D x))
    change |D x| / 2 ≤ |D z|
    linarith
  · intro z hz
    exact hrecognize (hball hz).1

omit [MeasureSpace E] [BorelSpace E] hvolume [FiniteDimensional ℝ F] in
/-- Under the project's checkable frozen-range condition, one positive-radius
cell simultaneously has the genuine original-fibre slice, lies in the real
IFT chart source, and has nonzero square Jacobian.  This is an end-to-end
local bridge for that special nonlinear class; it is not a claim that every
clean fibre has frozen range. -/
theorem exists_pos_radius_originalFibreC1COVCell_of_frozenRangeResidualClosure
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (hclosure : HasLocalFrozenRangeResidualClosure f x)
    (target_to_ambient :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) ≃L[ℝ] E) :
    ∃ r : ℝ, 0 < r ∧
      Metric.ball x r ⊆ (rankSelectedOrthogonalProductChart f hf x).source ∧
      (∀ z ∈ Metric.ball x r,
        (fderiv ℝ (ambientizedRankSelectedProductChart f hf x target_to_ambient) z).det ≠ 0) ∧
      ∀ z ∈ Metric.ball x r,
        (z ∈ originalFibre f x ↔
          rankSelectedOrthogonalProductChart f hf x z ∈
            ({derivativeRangeProjection (fderiv ℝ f x) (f x)} ×ˢ Set.univ)) := by
  rcases exists_local_rankSelectedOriginalFibreRecognition_of_frozenRangeResidualClosure
      f hf x hclosure with ⟨u, hu, husource, hrecognize⟩
  have hdet : {z | (fderiv ℝ (ambientizedRankSelectedProductChart f hf x target_to_ambient) z).det ≠ 0} ∈
      𝓝 x :=
    eventually_det_fderiv_ambientizedRankSelectedProductChart_ne_zero f hf x target_to_ambient
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hu hdet) with ⟨r, hr, hball⟩
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · intro z hz
    exact husource (hball hz).1
  · intro z hz
    exact hball hz |>.2
  · intro z hz
    exact hrecognize (hball hz).1

omit [MeasureSpace E] [BorelSpace E] hvolume [FiniteDimensional ℝ F] in
/-- The true ambientized chart derivative is available on every measurable
coordinate cell, hence also within that cell. -/
theorem hasFDerivWithinAt_ambientizedRankSelectedProductChart
    (f : E → F) (hf : ContDiff ℝ 1 f) (x z : E)
    (target_to_ambient :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) ≃L[ℝ] E)
    (s : Set E) :
    HasFDerivWithinAt (ambientizedRankSelectedProductChart f hf x target_to_ambient)
      (fderiv ℝ (ambientizedRankSelectedProductChart f hf x target_to_ambient) z) s z := by
  exact
    ((contDiff_ambientizedRankSelectedProductChart f hf x target_to_ambient).differentiable
      one_ne_zero z).hasFDerivAt.hasFDerivWithinAt

omit [FiniteDimensional ℝ F] in
/-- **Actual rank-selected square COV.**  The local change-of-variables
formula for the real IFT chart uses its canonical `fderiv`, not a caller's
derivative placeholder.  The determinant and target-coordinate normalization
remain explicit, as they must for the later `pi / J` argument. -/
theorem integralOn_ambientizedRankSelectedProductChart_image_eq_integralOn_fderiv
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (target_to_ambient :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) ≃L[ℝ] E)
    (s : Set E) (hs : MeasurableSet s)
    (hsource : s ⊆ (rankSelectedOrthogonalProductChart f hf x).source)
    (g : E → ℝ) :
    ∫ w in ambientizedRankSelectedProductChart f hf x target_to_ambient '' s, g w =
      ∫ z in s, |(fderiv ℝ (ambientizedRankSelectedProductChart f hf x target_to_ambient) z).det| *
        g (ambientizedRankSelectedProductChart f hf x target_to_ambient z) := by
  exact integralOn_ambientizedRankSelectedProductChart_image_eq_integralOn_abs_det
    f hf x target_to_ambient
    (fderiv ℝ (ambientizedRankSelectedProductChart f hf x target_to_ambient)) s hs hsource
    (fun z _ => hasFDerivWithinAt_ambientizedRankSelectedProductChart
      f hf x z target_to_ambient s) g

end

end VPSP.P1RankSelectedProductChartRegularity

#print axioms VPSP.P1RankSelectedProductChartRegularity.contDiff_rankSelectedProductCoordinate
#print axioms VPSP.P1RankSelectedProductChartRegularity.hasFDerivAt_rankSelectedProductCoordinate_at
#print axioms VPSP.P1RankSelectedProductChartRegularity.fderiv_rankSelectedProductCoordinate
#print axioms VPSP.P1RankSelectedProductChartRegularity.fderiv_ambientizedRankSelectedProductChart_base
#print axioms VPSP.P1RankSelectedProductChartRegularity.contDiff_ambientizedRankSelectedProductChart
#print axioms VPSP.P1RankSelectedProductChartRegularity.contDiff_two_rankSelectedProductCoordinate
#print axioms VPSP.P1RankSelectedProductChartRegularity.contDiff_two_ambientizedRankSelectedProductChart
#print axioms VPSP.P1RankSelectedProductChartRegularity.exists_contDiffAt_ambientizedDerivativeEquiv_and_inverse
#print axioms VPSP.P1RankSelectedProductChartRegularity.eventually_det_fderiv_ambientizedRankSelectedProductChart_ne_zero
#print axioms VPSP.P1RankSelectedProductChartRegularity.contDiffAt_rankSelectedOrthogonalProductChart_symm_of_ambientDet_ne_zero
#print axioms VPSP.P1RankSelectedProductChartRegularity.exists_pos_radius_ball_subset_rankSelectedChart_source_and_det_ne_zero
#print axioms VPSP.P1RankSelectedProductChartRegularity.exists_pos_radius_det_lower_bound_on_rankSelectedChart
#print axioms VPSP.P1RankSelectedProductChartRegularity.exists_pos_radius_originalFibreC1COVCell
#print axioms VPSP.P1RankSelectedProductChartRegularity.exists_pos_radius_originalFibreC1COVCell_of_frozenRangeResidualClosure
#print axioms VPSP.P1RankSelectedProductChartRegularity.hasFDerivWithinAt_ambientizedRankSelectedProductChart
#print axioms VPSP.P1RankSelectedProductChartRegularity.integralOn_ambientizedRankSelectedProductChart_image_eq_integralOn_fderiv
