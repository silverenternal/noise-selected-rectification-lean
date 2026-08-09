import Research.NoiseSelectedRectification.P2NSRSLocalChart
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Full local square-COV cell contract for NSR-S

This file packages the *derived* local information needed before a later
normal/coarea argument may begin.  Its source is a literal Euclidean ball,
its image is named explicitly, and its chart is the actual rank-selected
coordinate of the residual.  In particular, none of these objects is added
to `NSRSFibreSkeleton` as an interface field.

The result is deliberately a square ambient change-of-variables cell.  It
does not claim that these cells form a measurable normal-bundle atlas, nor
that their ambient determinant has already become a Hausdorff tangent density
times a reciprocal normal Gram factor.  Those are the remaining N1 theorem
obligations, recorded in `P2_N1_NORMAL_COAREA_GAP.md`.
-/

namespace VPSP.P2NSRSLocalCOVCell

open Filter MeasureTheory Set Topology
open scoped NNReal
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RankSelectedProductCoV
open VPSP.P1RankSelectedProductChartRegularity
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSLocalChart

noncomputable section

/-- The explicitly named source of a local NSR-S square-COV cell. -/
def localCOVCellSource {d : ℕ} (x : NSRSAmbient d) (r : ℝ) : Set (NSRSAmbient d) :=
  Metric.ball x r

/-- The explicitly named actual square coordinate of a local NSR-S cell. -/
def localCOVCellChart
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d) :
    NSRSAmbient d → NSRSAmbient d :=
  ambientizedRankSelectedProductChart data.forward
    (hclean.1.of_le (by norm_num)) x target_to_ambient

/-- The explicitly named image of a local NSR-S square-COV cell.  Borel
measurability of this image is intentionally not asserted here: it is a
separate Lusin--Souslin/tubular-atlas issue, rather than a consequence of
mere pointwise inverse-function data. -/
def localCOVCellImage
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d)
    (r : ℝ) : Set (NSRSAmbient d) :=
  localCOVCellChart data hclean x target_to_ambient '' localCOVCellSource x r

/-- The actual derivative field for a local NSR-S square-COV cell. -/
def localCOVCellDerivative
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d) :
    NSRSAmbient d → NSRSAmbient d →L[ℝ] NSRSAmbient d :=
  fun z => fderiv ℝ (localCOVCellChart data hclean x target_to_ambient) z

theorem localCOVCellSource_measurable {d : ℕ} (x : NSRSAmbient d) (r : ℝ) :
    MeasurableSet (localCOVCellSource x r) := by
  exact Metric.isOpen_ball.measurableSet

theorem localCOVCellChart_measurable
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d) :
    Measurable (localCOVCellChart data hclean x target_to_ambient) := by
  exact (contDiff_ambientizedRankSelectedProductChart data.forward
    (hclean.1.of_le (by norm_num)) x target_to_ambient).continuous.measurable

theorem localCOVCellChart_injOn_of_source_subset
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d)
    (s : Set (NSRSAmbient d))
    (hsource : s ⊆
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).source) :
    Set.InjOn (localCOVCellChart data hclean x target_to_ambient) s := by
  exact Set.InjOn.mono hsource
    (ambientizedRankSelectedProductChart_injOn_source data.forward
      (hclean.1.of_le (by norm_num)) x target_to_ambient)

theorem localCOVCell_hasFDerivWithinAt
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x z : NSRSAmbient d)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d)
    (s : Set (NSRSAmbient d)) :
    HasFDerivWithinAt (localCOVCellChart data hclean x target_to_ambient)
      (localCOVCellDerivative data hclean x target_to_ambient z) s z := by
  exact hasFDerivWithinAt_ambientizedRankSelectedProductChart data.forward
    (hclean.1.of_le (by norm_num)) x z target_to_ambient s

/-- The local source/image pair has the Borel control needed to use the
chart inverse on its actual image.  This is the Lusin--Souslin bridge in the
finite-dimensional square setting: it is derived from the named measurable
ball, actual derivative, and local injectivity, rather than added to the
NSR-S interface. -/
theorem localCOVCellImage_measurable_of_source_subset
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d)
    (r : ℝ)
    (hsource : localCOVCellSource x r ⊆
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).source) :
    MeasurableSet (localCOVCellImage data hclean x target_to_ambient r) := by
  exact measurable_image_of_fderivWithin (localCOVCellSource_measurable x r)
    (fun z hz => localCOVCell_hasFDerivWithinAt data hclean x z target_to_ambient
      (localCOVCellSource x r))
    (localCOVCellChart_injOn_of_source_subset data hclean x target_to_ambient
      (localCOVCellSource x r) hsource)

/-- The restriction of the actual local chart to its named source is a
measurable embedding.  Consequently its range is Borel and the inverse on
that range is measurable; this is the precise local inverse-control result
required before any countable stratum assembly. -/
theorem localCOVCellChart_restrict_measurableEmbedding_of_source_subset
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d)
    (r : ℝ)
    (hsource : localCOVCellSource x r ⊆
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).source) :
    MeasurableEmbedding ((localCOVCellSource x r).restrict
      (localCOVCellChart data hclean x target_to_ambient)) := by
  exact measurableEmbedding_of_fderivWithin (localCOVCellSource_measurable x r)
    (fun z hz => localCOVCell_hasFDerivWithinAt data hclean x z target_to_ambient
      (localCOVCellSource x r))
    (localCOVCellChart_injOn_of_source_subset data hclean x target_to_ambient
      (localCOVCellSource x r) hsource)

/-- A selected local COV ball contains a strictly smaller **compact convex**
subcell on which the actual nonlinear chart is Lipschitz.  This is the exact
regularity datum required by the Euclidean coarea theorem; it is derived from
the literal `C¹` residual chart, rather than appended as a normal-atlas
field.  The result intentionally stops short of coarea: the missing bridge is
the Hausdorff fibre disintegration itself, not local Lipschitz regularity. -/
theorem exists_compact_lipschitz_subcell_of_source_subset
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d)
    (r : ℝ) (hr : 0 < r)
    (hsource : localCOVCellSource x r ⊆
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).source) :
    ∃ rho : ℝ, ∃ K : ℝ≥0,
      0 < rho ∧ rho < r ∧
      Metric.closedBall x rho ⊆ localCOVCellSource x r ∧
      Metric.closedBall x rho ⊆
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).source ∧
      MeasurableSet (Metric.closedBall x rho) ∧
      IsCompact (Metric.closedBall x rho) ∧
      LipschitzOnWith K (localCOVCellChart data hclean x target_to_ambient)
        (Metric.closedBall x rho) := by
  let rho : ℝ := r / 2
  have hrho : 0 < rho := by
    dsimp [rho]
    linarith
  have hrho_lt : rho < r := by
    dsimp [rho]
    linarith
  have hsub : Metric.closedBall x rho ⊆ localCOVCellSource x r := by
    exact Metric.closedBall_subset_ball hrho_lt
  have hchart_source : Metric.closedBall x rho ⊆
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).source :=
    hsub.trans hsource
  obtain ⟨K, hK⟩ := ContDiffOn.exists_lipschitzOnWith
    ((contDiff_ambientizedRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x target_to_ambient).contDiffOn)
    one_ne_zero (convex_closedBall x rho) (isCompact_closedBall x rho)
  exact ⟨rho, K, hrho, hrho_lt, hsub, hchart_source,
    Metric.isClosed_closedBall.measurableSet, isCompact_closedBall x rho, hK⟩

/-- The named image of a local NSR-S cell satisfies the genuine square
change-of-variables identity with the literal chart derivative.  This is the
maximal COV conclusion supplied by the local inverse-function argument; it
is intentionally not rewritten as a Hausdorff/coarea formula. -/
theorem integralOn_localCOVCellImage_eq_integralOn_actualDerivative
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d)
    (r : ℝ)
    (hsource : localCOVCellSource x r ⊆
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).source)
    (g : NSRSAmbient d → ℝ) :
    ∫ w in localCOVCellImage data hclean x target_to_ambient r, g w =
      ∫ z in localCOVCellSource x r,
        |(localCOVCellDerivative data hclean x target_to_ambient z).det| *
          g (localCOVCellChart data hclean x target_to_ambient z) := by
  exact integralOn_ambientizedRankSelectedProductChart_image_eq_integralOn_fderiv
    data.forward (hclean.1.of_le (by norm_num)) x target_to_ambient
    (localCOVCellSource x r) (localCOVCellSource_measurable x r) hsource g

/-- **N1 local cell contract.**  For every desired Jacobian tolerance, the
literal residual supplies one measurable ball on which the actual chart has a
named image, is injective, has its genuine derivative, has a positive
Jacobian lower bound, and differs from its base Jacobian by less than that
tolerance.  Its zero slice still recognizes `forward = target`.

This is a local quantitative statement.  It gives no stratumwise measurable
choice of the radii and no `dH / J` coarea identity. -/
theorem exists_quantitative_local_targetFibreCOVCell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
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
      (∀ z ∈ localCOVCellSource x r,
        (data.forward z = data.target ↔
          rankSelectedOrthogonalProductChart data.forward
            (hclean.1.of_le (by norm_num)) x z ∈
              ({derivativeRangeProjection (fderiv ℝ data.forward x) (data.forward x)} ×ˢ Set.univ))) := by
  rcases exists_local_targetFibreC1COVCell data hclean alpha hx target_to_ambient with
    ⟨r0, c, hr0, hc, hsource0, hdet0, htarget0⟩
  let D : NSRSAmbient d → ℝ := fun z =>
    (localCOVCellDerivative data hclean x target_to_ambient z).det
  have hcont : Continuous D := by
    exact ContinuousLinearMap.continuous_det.comp
      ((contDiff_ambientizedRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x target_to_ambient).continuous_fderiv one_ne_zero)
  have hnear : {z | D z ∈ Metric.ball (D x) delta} ∈ 𝓝 x :=
    hcont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hdelta)
  rcases Metric.mem_nhds_iff.mp hnear with ⟨r1, hr1, hball1⟩
  let r : ℝ := min r0 r1
  have hr : 0 < r := lt_min hr0 hr1
  have hr0_le : r ≤ r0 := min_le_left _ _
  have hr1_le : r ≤ r1 := min_le_right _ _
  refine ⟨r, c, hr, hc, ?_, localCOVCellSource_measurable x r, ?_,
    localCOVCellChart_measurable data hclean x target_to_ambient, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact hsource0 (Metric.ball_subset_ball hr0_le hz)
  · exact localCOVCellChart_injOn_of_source_subset data hclean x target_to_ambient
      (localCOVCellSource x r) (by
        intro z hz
        exact hsource0 (Metric.ball_subset_ball hr0_le hz))
  · intro z hz
    exact localCOVCell_hasFDerivWithinAt data hclean x z target_to_ambient
      (localCOVCellSource x r)
  · intro z hz
    exact hdet0 z (Metric.ball_subset_ball hr0_le hz)
  · intro z hz
    have hz_near := hball1 (Metric.ball_subset_ball hr1_le hz)
    change |D z - D x| < delta at hz_near
    exact hz_near
  · intro z hz
    exact htarget0 z (Metric.ball_subset_ball hr0_le hz)

end

end VPSP.P2NSRSLocalCOVCell

#print axioms VPSP.P2NSRSLocalCOVCell.localCOVCellSource_measurable
#print axioms VPSP.P2NSRSLocalCOVCell.localCOVCellChart_measurable
#print axioms VPSP.P2NSRSLocalCOVCell.localCOVCellChart_injOn_of_source_subset
#print axioms VPSP.P2NSRSLocalCOVCell.localCOVCell_hasFDerivWithinAt
#print axioms VPSP.P2NSRSLocalCOVCell.localCOVCellImage_measurable_of_source_subset
#print axioms VPSP.P2NSRSLocalCOVCell.localCOVCellChart_restrict_measurableEmbedding_of_source_subset
#print axioms VPSP.P2NSRSLocalCOVCell.exists_compact_lipschitz_subcell_of_source_subset
#print axioms VPSP.P2NSRSLocalCOVCell.integralOn_localCOVCellImage_eq_integralOn_actualDerivative
#print axioms VPSP.P2NSRSLocalCOVCell.exists_quantitative_local_targetFibreCOVCell
