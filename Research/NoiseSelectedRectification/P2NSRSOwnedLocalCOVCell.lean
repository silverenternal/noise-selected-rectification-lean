import Research.NoiseSelectedRectification.P2NSRSLocalCOVCell
import Research.NoiseSelectedRectification.P2NSRSStratumOwnership

/-!
# Quantitative local COV cells owned by literal NSR-S strata

This is the first N1 theorem whose zero slice belongs to an individual
literal stratum rather than merely to the entire target fibre.  The ownership
premise is a geometry predicate over the existing literal strata; it is not a
prebuilt chart family or an analytic envelope.
-/

namespace VPSP.P2NSRSOwnedLocalCOVCell

open Filter Set Topology
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1CleanStratumLocalRecognition
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RankSelectedProductChartRegularity
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSStratumOwnership

noncomputable section

/-- The canonical ambientization for an NSR-S local product chart.  It is the
inverse of the derivative-derived rank-selected product equivalence, so no
pointwise basis choice or target-coordinate datum remains external to the
geometry. -/
noncomputable def canonicalTargetToAmbient
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) :
    ((fderiv ℝ data.forward x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
        NSRSAmbient d :=
  (rankSelectedOrthogonalProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x).symm

/-- Canonical ambientization exactly cancels the derivative-derived
rank-selected product equivalence at its own base point.  This is a genuine
normalization of the *actual* square COV coordinate, not an auxiliary linear
chart: its base derivative is therefore the ambient identity. -/
theorem canonical_ambientizedDerivativeEquiv_eq_refl
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) :
    ambientizedRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x (canonicalTargetToAmbient data hclean x) =
      ContinuousLinearEquiv.refl ℝ (NSRSAmbient d) := by
  ext z
  simp [ambientizedRankSelectedProductDerivativeEquiv, canonicalTargetToAmbient]

/-- The named canonical COV chart has literal identity Fréchet derivative at
its selected centre.  The nonlinear normal-volume coefficient is consequently
not hidden in a coordinate determinant at the base: it remains the separate
derivative-derived `normalGram` calibrated in `P2NSRSNormalGramBase`. -/
theorem fderiv_canonical_localCOVCellChart_base
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) :
    localCOVCellDerivative data hclean x (canonicalTargetToAmbient data hclean x) x =
      ContinuousLinearMap.id ℝ (NSRSAmbient d) := by
  unfold localCOVCellDerivative localCOVCellChart
  rw [fderiv_ambientizedRankSelectedProductChart_base]
  rw [canonical_ambientizedDerivativeEquiv_eq_refl]
  rfl

/-- The canonical square COV determinant is one at the centre.  This fact is
used only to separate the coordinate normalization from the intrinsic normal
Gram; it must not be rewritten as a whole-cell Hausdorff/coarea identity. -/
theorem abs_det_fderiv_canonical_localCOVCellChart_base
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) :
    |(localCOVCellDerivative data hclean x (canonicalTargetToAmbient data hclean x) x).det| = 1 := by
  rw [fderiv_canonical_localCOVCellChart_base]
  change |(LinearMap.id : NSRSAmbient d →ₗ[ℝ] NSRSAmbient d).det| = 1
  rw [LinearMap.det_id]
  norm_num

/-- **Owned N1 local cell.**  An arbitrary measurable fibre refinement is
not enough for this conclusion; `HasLocalStratumOwnership` supplies exactly
the geometric owner needed to turn the local full-fibre chart into a local
stratum chart.  All other fields remain derived from the actual residual. -/
theorem exists_quantitative_owned_localCOVCell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      localCOVCellSource x r ⊆
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).source ∧
      MeasurableSet (localCOVCellSource x r) ∧
      Set.InjOn (localCOVCellChart data hclean x target_to_ambient)
        (localCOVCellSource x r) ∧
      Measurable (localCOVCellChart data hclean x target_to_ambient) ∧
      (∀ z ∈ localCOVCellSource x r,
        HasFDerivWithinAt (localCOVCellChart data hclean x target_to_ambient)
          (localCOVCellDerivative data hclean x target_to_ambient z)
          (localCOVCellSource x r) z) ∧
      (∀ z ∈ localCOVCellSource x r,
        c ≤ |(localCOVCellDerivative data hclean x target_to_ambient z).det|) ∧
      (∀ z ∈ localCOVCellSource x r,
        |(localCOVCellDerivative data hclean x target_to_ambient z).det -
          (localCOVCellDerivative data hclean x target_to_ambient x).det| < delta) ∧
      (∀ z ∈ localCOVCellSource x r, z ∈ data.stratum alpha ↔
        rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x z ∈
            ({derivativeRangeProjection (fderiv ℝ data.forward x) (data.forward x)} ×ˢ Set.univ)) ∧
      (∀ z ∈ localCOVCellSource x r,
        data.forward z = data.target ↔ z ∈ data.stratum alpha) := by
  rcases howner alpha x hx with ⟨u_target, hu_target, htarget⟩
  rcases Metric.mem_nhds_iff.mp hu_target with ⟨r_target, hr_target, hball_target⟩
  rcases exists_local_stratum_recognition data hclean howner alpha hx with
    ⟨u, hu, hu_source, hu_stratum⟩
  rcases Metric.mem_nhds_iff.mp hu with ⟨r_owner, hr_owner, hball_owner⟩
  rcases exists_pos_radius_det_lower_bound_on_rankSelectedChart data.forward
    (hclean.1.of_le (by norm_num)) x target_to_ambient with
    ⟨r_det, c, hr_det, hc, hdet_source, hdet_lower⟩
  let D : NSRSAmbient d → ℝ := fun z =>
    (localCOVCellDerivative data hclean x target_to_ambient z).det
  have hcont : Continuous D := by
    exact ContinuousLinearMap.continuous_det.comp
      ((contDiff_ambientizedRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x target_to_ambient).continuous_fderiv one_ne_zero)
  have hnear : {z | D z ∈ Metric.ball (D x) delta} ∈ 𝓝 x :=
    hcont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hdelta)
  rcases Metric.mem_nhds_iff.mp hnear with ⟨r_dist, hr_dist, hball_dist⟩
  let r : ℝ := min (min r_owner r_target) (min r_det r_dist)
  have hr : 0 < r := lt_min (lt_min hr_owner hr_target) (lt_min hr_det hr_dist)
  have hr_owner_le : r ≤ r_owner :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hr_target_le : r ≤ r_target :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hr_det_le : r ≤ r_det :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_dist_le : r ≤ r_dist :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨r, c, hr, hc, ?_, localCOVCellSource_measurable x r, ?_,
    localCOVCellChart_measurable data hclean x target_to_ambient, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact hdet_source (Metric.ball_subset_ball hr_det_le hz)
  · exact localCOVCellChart_injOn_of_source_subset data hclean x target_to_ambient
      (localCOVCellSource x r) (by
        intro z hz
        exact hdet_source (Metric.ball_subset_ball hr_det_le hz))
  · intro z hz
    exact localCOVCell_hasFDerivWithinAt data hclean x z target_to_ambient
      (localCOVCellSource x r)
  · intro z hz
    exact hdet_lower z (Metric.ball_subset_ball hr_det_le hz)
  · intro z hz
    have hz_near := hball_dist (Metric.ball_subset_ball hr_dist_le hz)
    change |D z - D x| < delta at hz_near
    exact hz_near
  · intro z hz
    exact hu_stratum (hball_owner (Metric.ball_subset_ball hr_owner_le hz))
  · intro z hz
    exact htarget (hball_target (Metric.ball_subset_ball hr_target_le hz))

/-- The owned local COV cell can be selected with the canonical
derivative-derived ambientization.  This removes the last per-cell coordinate
choice from the N1 construction; the theorem remains local and makes no
Hausdorff/coarea claim. -/
theorem exists_canonical_quantitative_owned_localCOVCell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      localCOVCellSource x r ⊆
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).source ∧
      MeasurableSet (localCOVCellSource x r) ∧
      Set.InjOn (localCOVCellChart data hclean x (canonicalTargetToAmbient data hclean x))
        (localCOVCellSource x r) ∧
      Measurable (localCOVCellChart data hclean x (canonicalTargetToAmbient data hclean x)) ∧
      (∀ z ∈ localCOVCellSource x r,
        HasFDerivWithinAt (localCOVCellChart data hclean x (canonicalTargetToAmbient data hclean x))
          (localCOVCellDerivative data hclean x (canonicalTargetToAmbient data hclean x) z)
          (localCOVCellSource x r) z) ∧
      (∀ z ∈ localCOVCellSource x r,
        c ≤ |(localCOVCellDerivative data hclean x (canonicalTargetToAmbient data hclean x) z).det|) ∧
      (∀ z ∈ localCOVCellSource x r,
        |(localCOVCellDerivative data hclean x (canonicalTargetToAmbient data hclean x) z).det -
          (localCOVCellDerivative data hclean x (canonicalTargetToAmbient data hclean x) x).det| < delta) ∧
      (∀ z ∈ localCOVCellSource x r, z ∈ data.stratum alpha ↔
        rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x z ∈
            ({derivativeRangeProjection (fderiv ℝ data.forward x) (data.forward x)} ×ˢ Set.univ)) ∧
      (∀ z ∈ localCOVCellSource x r,
        data.forward z = data.target ↔ z ∈ data.stratum alpha) := by
  exact exists_quantitative_owned_localCOVCell data hclean howner alpha hx
    (canonicalTargetToAmbient data hclean x) hdelta

end

end VPSP.P2NSRSOwnedLocalCOVCell

#print axioms VPSP.P2NSRSOwnedLocalCOVCell.exists_quantitative_owned_localCOVCell
#print axioms VPSP.P2NSRSOwnedLocalCOVCell.exists_canonical_quantitative_owned_localCOVCell
#print axioms VPSP.P2NSRSOwnedLocalCOVCell.fderiv_canonical_localCOVCellChart_base
#print axioms VPSP.P2NSRSOwnedLocalCOVCell.abs_det_fderiv_canonical_localCOVCellChart_base
