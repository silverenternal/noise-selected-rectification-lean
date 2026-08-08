import Research.NoiseSelectedRectification.P1TwoVariableTubeNormalEnvelope
import Research.NoiseSelectedRectification.P1QuadraticNormalEnvelope

/-!
# Countable actual planar tube masses from intrinsic geometry

This module is the countable local-to-global *mass* bridge for P1.  It is
deliberately more concrete than `IntrinsicCleanChartFamily`: every branch
contains its real planar chart, derivative, ambient likelihood, tangential
majorant, residual, and normal-window calculation.  A summable conclusion is
derived from `GaussianTubeGeometry`; it is not stored as a chart-envelope
field.

The result concerns the sum of actual chart-image masses.  Covering the
near-level set, controlling overlap, and converting this tube sum into the
full normalized posterior remain separate obligations of the general P1
theorem.  Keeping that boundary explicit prevents a local mass calculation
from being misreported as posterior-law convergence.
-/

namespace VPSP.P1CountablePlanarTubeMass

open MeasureTheory Set
open VPSP.P1IntrinsicTubeBudget
open VPSP.P1TwoVariableTubeNormalEnvelope
open VPSP.P1QuadraticNormalEnvelope
open Filter Topology

noncomputable section

variable {G : Type*} [NormedAddCommGroup G]

/-- The ordinary tail of a summable real sequence vanishes.  It is written in
the `i + N` form used by the countable tube exhaustion, so later small-noise
arguments can expose a finite/head-versus-tail split without an untracked
interchange of limits. -/
theorem tendsto_tsum_nat_add_of_summable (f : ℕ → ℝ) (hf : Summable f) :
    Tendsto (fun N : ℕ => ∑' i : ℕ, f (i + N)) atTop (𝓝 0) := by
  have hpartial : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, f i)
      atTop (𝓝 (∑' i : ℕ, f i)) :=
    hf.hasSum.tendsto_sum_nat
  have hconstant : Tendsto (fun _ : ℕ => ∑' i : ℕ, f i)
      atTop (𝓝 (∑' i : ℕ, f i)) := tendsto_const_nhds
  have hdifference : Tendsto (fun N : ℕ =>
      (∑' i : ℕ, f i) - ∑ i ∈ Finset.range N, f i) atTop (𝓝 0) := by
    simpa using hconstant.sub hpartial
  apply hdifference.congr'
  filter_upwards with N
  have hsplit := hf.sum_add_tsum_nat_add N
  linarith

/-- Actual countable planar tube data.  The fields are analytic/geometric
facts about the supplied chart family, not an abstract posterior majorant.
The runtime coordinate inequality retains the literal determinant and
ambient likelihood, while `tangential_mass` is the place where prior weight,
tangential volume, radius, and overlap must be accounted for. -/
structure CountablePlanarTubeData (geometry : GaussianTubeGeometry) where
  chart : ℕ → ℝ × ℝ → ℝ × ℝ
  derivative : ℕ → ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ
  /-- The true ambient likelihood is noise-indexed.  Keeping `epsilon`
  explicit is essential: a positive-refresh Gaussian posterior is not one
  fixed density whose mass happens to shrink with the refresh scale. -/
  ambient : ℝ → ℕ → ℝ × ℝ → ℝ
  tangential : ℕ → ℝ → ℝ
  residual : ℕ → ℝ → ℝ → G
  tangentSet : ℕ → Set ℝ
  tangentSet_measurable : ∀ i, MeasurableSet (tangentSet i)
  ambient_nonneg : ∀ epsilon i x, 0 ≤ ambient epsilon i x
  derivative_ok : ∀ i z,
    z ∈ (tangentSet i ×ˢ Icc (-geometry.normalRadius i) (geometry.normalRadius i)) →
      HasFDerivWithinAt (chart i) (derivative i z)
        (tangentSet i ×ˢ Icc (-geometry.normalRadius i) (geometry.normalRadius i)) z
  injective : ∀ i, Set.InjOn (chart i)
    (tangentSet i ×ˢ Icc (-geometry.normalRadius i) (geometry.normalRadius i))
  tangential_integrable : ∀ i, Integrable (tangential i) volume
  tangential_nonneg : ∀ i s, 0 ≤ tangential i s
  coordinate_integrable : ∀ epsilon i, IntegrableOn (fun z : ℝ × ℝ =>
    |(derivative i z).det| * ambient epsilon i (chart i z))
      (tangentSet i ×ˢ Icc (-geometry.normalRadius i) (geometry.normalRadius i)) volume
  /-- The scale-free normal lower inequality.  The theorem below substitutes
  the runtime `epsilon` into the Gaussian denominator, so this geometric
  field is independent of that small-noise parameter. -/
  normal_lower : ∀ i s, s ∈ tangentSet i → ∀ h, |h| ≤ geometry.normalRadius i →
    (geometry.normalJacobianLower i / 2) * |h| ≤ ‖residual i s h‖
  tangential_mass : ∀ i,
    ∫ s : ℝ, tangential i s ∂volume ≤
      geometry.overlapMultiplicity i * geometry.weightedTangentialSize i /
        geometry.normalRadius i

/-- Quantitative refinement of a genuine planar tube atlas.  The base atlas
already contains the actual charts, likelihoods, derivatives and source
weights.  This refinement adds the *real nonlinear normal form* needed to
shrink a geometric tube to the simultaneously valid quadratic window.

It is intentionally not a new envelope hypothesis: `normal_lower` for the
effective atlas is derived below from `normal_linear_lower` and
`quadratic_remainder`.  This is the planar codimension-one implementation of
the coupled `(L + 1) / a` condition in the P1 target. -/
structure QuadraticPlanarTubeRefinement (geometry : GaussianTubeGeometry) where
  base : CountablePlanarTubeData (G := G) geometry
  normalLinear : ℕ → ℝ → ℝ → G
  remainderScale : ℕ → ℝ
  remainderScale_nonneg : ∀ i, 0 ≤ remainderScale i
  normal_linear_lower : ∀ i s, s ∈ base.tangentSet i → ∀ h,
    geometry.normalJacobianLower i * |h| ≤ ‖normalLinear i s h‖
  quadratic_remainder : ∀ i s, s ∈ base.tangentSet i → ∀ h,
    |h| ≤ geometry.normalRadius i →
      ‖base.residual i s h - normalLinear i s h‖ ≤ remainderScale i * |h| ^ 2

/-- The radius on which both the pre-existing geometric chart and the
quadratic normal form are valid. -/
def QuadraticPlanarTubeRefinement.effectiveRadius
    {geometry : GaussianTubeGeometry}
    (data : QuadraticPlanarTubeRefinement (G := G) geometry) (i : ℕ) : ℝ :=
  effectiveNormalRadius (geometry.normalRadius i) (geometry.normalJacobianLower i)
    (data.remainderScale i)

theorem QuadraticPlanarTubeRefinement.effectiveRadius_pos
    {geometry : GaussianTubeGeometry}
    (data : QuadraticPlanarTubeRefinement (G := G) geometry) (i : ℕ) :
    0 < data.effectiveRadius i := by
  exact effectiveNormalRadius_pos (geometry.normalRadius_pos i)
    (geometry.normalJacobianLower_pos i) (data.remainderScale_nonneg i)

theorem QuadraticPlanarTubeRefinement.effectiveRadius_le_raw
    {geometry : GaussianTubeGeometry}
    (data : QuadraticPlanarTubeRefinement (G := G) geometry) (i : ℕ) :
    data.effectiveRadius i ≤ geometry.normalRadius i := by
  exact effectiveNormalRadius_le_geometricRadius _ _ _

theorem QuadraticPlanarTubeRefinement.effectiveRadius_le_quadratic
    {geometry : GaussianTubeGeometry}
    (data : QuadraticPlanarTubeRefinement (G := G) geometry) (i : ℕ) :
    data.effectiveRadius i ≤ geometry.normalJacobianLower i /
      (2 * (data.remainderScale i + 1)) := by
  exact effectiveNormalRadius_le_quadraticScale _ _ _

/-- The same physical geometry with the usable radius corrected by the
quantitative normal form.  All tangential, overlap and normal-scale fields
are retained; only an over-wide normal coordinate range is removed. -/
def QuadraticPlanarTubeRefinement.effectiveGeometry
    {geometry : GaussianTubeGeometry}
    (data : QuadraticPlanarTubeRefinement (G := G) geometry) : GaussianTubeGeometry where
  normalRadius := data.effectiveRadius
  normalJacobianLower := geometry.normalJacobianLower
  weightedTangentialSize := geometry.weightedTangentialSize
  overlapMultiplicity := geometry.overlapMultiplicity
  normalRadius_pos := data.effectiveRadius_pos
  normalJacobianLower_pos := geometry.normalJacobianLower_pos
  weightedTangentialSize_nonneg := geometry.weightedTangentialSize_nonneg
  overlapMultiplicity_nonneg := geometry.overlapMultiplicity_nonneg

/-- The actual complexity induced by shrinking a planar normal window.  It
contains the coupled curvature-to-scale term explicitly, so a proof cannot
reuse the raw-radius summability certificate after the valid window has
become smaller. -/
def QuadraticPlanarTubeRefinement.coupledEffectiveBudget
    {geometry : GaussianTubeGeometry}
    (data : QuadraticPlanarTubeRefinement (G := G) geometry) (i : ℕ) : ℝ :=
  (geometry.overlapMultiplicity i * geometry.weightedTangentialSize i /
    geometry.normalJacobianLower i) *
      ((geometry.normalRadius i)⁻¹ +
        2 * (data.remainderScale i + 1) / geometry.normalJacobianLower i)

/-- The effective planar tube budget is controlled by the exact coupled
window cost.  This is the local-to-countable bridge missing from a treatment
which lists `a⁻¹` and `L` as unrelated regularity penalties. -/
theorem QuadraticPlanarTubeRefinement.gaussianTubeBudget_effective_le_coupledBudget
    {geometry : GaussianTubeGeometry}
    (data : QuadraticPlanarTubeRefinement (G := G) geometry) (i : ℕ) :
    gaussianTubeBudget data.effectiveGeometry i ≤ data.coupledEffectiveBudget i := by
  have hfactor : 0 ≤ geometry.overlapMultiplicity i * geometry.weightedTangentialSize i /
      geometry.normalJacobianLower i := by
    exact div_nonneg
      (mul_nonneg (geometry.overlapMultiplicity_nonneg i)
        (geometry.weightedTangentialSize_nonneg i))
      (geometry.normalJacobianLower_pos i).le
  have hwindow := effectiveNormalRadius_inv_le_coupledCost
    (geometry.normalRadius_pos i) (geometry.normalJacobianLower_pos i)
    (data.remainderScale_nonneg i)
  have hmul := mul_le_mul_of_nonneg_left hwindow hfactor
  change geometry.overlapMultiplicity i * geometry.weightedTangentialSize i /
      (data.effectiveRadius i * geometry.normalJacobianLower i) ≤ _
  rw [show geometry.overlapMultiplicity i * geometry.weightedTangentialSize i /
      (data.effectiveRadius i * geometry.normalJacobianLower i) =
        (geometry.overlapMultiplicity i * geometry.weightedTangentialSize i /
          geometry.normalJacobianLower i) * (data.effectiveRadius i)⁻¹ by
      field_simp [ne_of_gt (data.effectiveRadius_pos i),
        ne_of_gt (geometry.normalJacobianLower_pos i)]]
  exact hmul

/-- Summability of the explicit coupled complexity, rather than a supplied
chart-envelope series, transfers to the effective actual tube budget. -/
theorem QuadraticPlanarTubeRefinement.summable_effectiveBudget_of_summableCoupledBudget
    {geometry : GaussianTubeGeometry}
    (data : QuadraticPlanarTubeRefinement (G := G) geometry)
    (hsummable : Summable data.coupledEffectiveBudget) :
    Summable (gaussianTubeBudget data.effectiveGeometry) := by
  apply hsummable.of_nonneg_of_le
  · intro i
    exact gaussianTubeBudget_nonneg _ i
  · intro i
    exact data.gaussianTubeBudget_effective_le_coupledBudget i

private theorem QuadraticPlanarTubeRefinement.effectiveTube_subset_raw
    {geometry : GaussianTubeGeometry}
    (data : QuadraticPlanarTubeRefinement (G := G) geometry) (i : ℕ) :
    data.base.tangentSet i ×ˢ
        Icc (-(data.effectiveGeometry.normalRadius i)) (data.effectiveGeometry.normalRadius i) ⊆
      data.base.tangentSet i ×ˢ Icc (-geometry.normalRadius i) (geometry.normalRadius i) := by
  rintro ⟨s, h⟩ hs
  rcases hs with ⟨hs, hh⟩
  refine ⟨hs, ?_⟩
  have hwindow := data.effectiveRadius_le_raw i
  change h ∈ Icc (-data.effectiveRadius i) (data.effectiveRadius i) at hh
  change h ∈ Icc (-geometry.normalRadius i) (geometry.normalRadius i)
  constructor <;> linarith [hh.1, hh.2]

/-- Convert a quantitative normal-form refinement into an actual effective
planar tube atlas.  The conversion reuses the real chart and likelihood data,
restricts them to the certified window, and *derives* its normal lower bound
from the nonlinear quadratic estimate.  It therefore rules out the common
but invalid step of keeping the original radius after the remainder has grown.
-/
def QuadraticPlanarTubeRefinement.toEffectivePlanarTubeData
    {geometry : GaussianTubeGeometry}
    (data : QuadraticPlanarTubeRefinement (G := G) geometry) :
    CountablePlanarTubeData (G := G) data.effectiveGeometry where
  chart := data.base.chart
  derivative := data.base.derivative
  ambient := data.base.ambient
  tangential := data.base.tangential
  residual := data.base.residual
  tangentSet := data.base.tangentSet
  tangentSet_measurable := data.base.tangentSet_measurable
  ambient_nonneg := data.base.ambient_nonneg
  derivative_ok := by
    intro i z hz
    exact (data.base.derivative_ok i z (data.effectiveTube_subset_raw i hz)).mono
      (data.effectiveTube_subset_raw i)
  injective := by
    intro i
    exact (data.base.injective i).mono (data.effectiveTube_subset_raw i)
  tangential_integrable := data.base.tangential_integrable
  tangential_nonneg := data.base.tangential_nonneg
  coordinate_integrable := by
    intro epsilon i
    exact (data.base.coordinate_integrable epsilon i).mono_set
      (data.effectiveTube_subset_raw i)
  normal_lower := by
    intro i s hs h hh
    have hraw : |h| ≤ geometry.normalRadius i := by
      have hwindow : |h| ≤ data.effectiveRadius i := by
        simpa [QuadraticPlanarTubeRefinement.effectiveGeometry] using hh
      exact hwindow.trans (data.effectiveRadius_le_raw i)
    have hanalytic : |h| ≤ geometry.normalJacobianLower i /
        (2 * (data.remainderScale i + 1)) := by
      have hwindow : |h| ≤ data.effectiveRadius i := by
        simpa [QuadraticPlanarTubeRefinement.effectiveGeometry] using hh
      exact hwindow.trans (data.effectiveRadius_le_quadratic i)
    have hlinear : geometry.normalJacobianLower i * ‖h‖ ≤
        ‖data.normalLinear i s h‖ := by
      simpa only [Real.norm_eq_abs] using data.normal_linear_lower i s hs h
    have hrem : ‖data.base.residual i s h - data.normalLinear i s h‖ ≤
        data.remainderScale i * ‖h‖ ^ 2 := by
      simpa only [Real.norm_eq_abs] using data.quadratic_remainder i s hs h hraw
    have hlower := norm_lower_of_linear_scale_and_quadratic_remainder
      (data.base.residual i s) (data.normalLinear i s)
      (geometry.normalJacobianLower i) (data.remainderScale i) h
      (geometry.normalJacobianLower_pos i) (data.remainderScale_nonneg i)
      hlinear hrem (by simpa only [Real.norm_eq_abs] using hanalytic)
    change (geometry.normalJacobianLower i / 2) * |h| ≤ ‖data.base.residual i s h‖
    exact hlower
  tangential_mass := by
    intro i
    have hbase := data.base.tangential_mass i
    have hnum : 0 ≤ geometry.overlapMultiplicity i * geometry.weightedTangentialSize i :=
      mul_nonneg (geometry.overlapMultiplicity_nonneg i)
        (geometry.weightedTangentialSize_nonneg i)
    have heffective : 0 < data.effectiveRadius i := data.effectiveRadius_pos i
    have hden : data.effectiveRadius i ≤ geometry.normalRadius i :=
      data.effectiveRadius_le_raw i
    calc
      ∫ s : ℝ, data.base.tangential i s ∂volume ≤
          geometry.overlapMultiplicity i * geometry.weightedTangentialSize i /
            geometry.normalRadius i := hbase
      _ ≤ geometry.overlapMultiplicity i * geometry.weightedTangentialSize i /
          data.effectiveRadius i :=
        div_le_div_of_nonneg_left hnum heffective hden
      _ = data.effectiveGeometry.overlapMultiplicity i *
          data.effectiveGeometry.weightedTangentialSize i /
            data.effectiveGeometry.normalRadius i := by
        rfl

/-- The literal normal tube domain of one indexed chart. -/
def tubeDomain {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry) (i : ℕ) : Set (ℝ × ℝ) :=
  data.tangentSet i ×ˢ Icc (-geometry.normalRadius i) (geometry.normalRadius i)

/-- The literal image of one actual chart. -/
def tubeImage {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry) (i : ℕ) : Set (ℝ × ℝ) :=
  data.chart i '' tubeDomain data i

/-- Unnormalized ambient likelihood mass on one actual chart image. -/
def tubeMass {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry) (epsilon : ℝ) (i : ℕ) : ℝ :=
  ∫ x in tubeImage data i, data.ambient epsilon i x ∂volume

/-- The canonical measurable allocation of an overlapping countable atlas:
the `i`-th chart retains only points not already owned by a smaller index.
It is an actual set partition, not a formal division by a claimed overlap
multiplicity.  This lets a later theorem keep the geometry's overlap factor
in the local budget while still integrating one global density exactly. -/
def allocatedTubeImage {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry) (i : ℕ) : Set (ℝ × ℝ) :=
  tubeImage data i \ ⋃ j ∈ Finset.range i, tubeImage data j

/-- The literal mass assigned to one chart after canonical overlap
allocation. -/
def allocatedTubeMass {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry) (epsilon : ℝ) (i : ℕ) : ℝ :=
  ∫ x in allocatedTubeImage data i, data.ambient epsilon i x ∂volume

/-- A chart mass in the natural one-normal small-noise scaling.  The division
is made explicit rather than absorbed into a chart coefficient: for a
codimension-one tube the preceding COV bound is `O(epsilon)`, so this is the
quantity which can have a noise-uniform countable tightness bound. -/
def rescaledTubeMass {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry) (epsilon : ℝ) (i : ℕ) : ℝ :=
  tubeMass data epsilon i / epsilon

/-- Scale-normalized mass of the literal least-index allocation.  Unlike the
raw chart mass this is a disjoint piece of the actual global density, so its
tail can be used directly in a finite-head/adaptive-tail posterior split. -/
def rescaledAllocatedTubeMass {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry) (epsilon : ℝ) (i : ℕ) : ℝ :=
  allocatedTubeMass data epsilon i / epsilon

theorem tubeImage_integrableOn {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry) (epsilon : ℝ) (i : ℕ) :
    IntegrableOn (data.ambient epsilon i) (tubeImage data i) volume := by
  unfold tubeImage tubeDomain
  apply (VPSP.P1TwoVariableTubeJacobian.integrableOn_image_iff_integrableOn_abs_det_fderiv_mul
    (data.chart i) (data.derivative i)
    (data.tangentSet i ×ˢ Icc (-geometry.normalRadius i) (geometry.normalRadius i))
    ((data.tangentSet_measurable i).prod measurableSet_Icc)
    (fun z hz => data.derivative_ok i z hz)
    (data.injective i) (data.ambient epsilon i)).mpr
  exact data.coordinate_integrable epsilon i

theorem allocatedTubeImage_subset {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry) (i : ℕ) :
    allocatedTubeImage data i ⊆ tubeImage data i := by
  intro x hx
  exact hx.1

theorem allocatedTubeImage_measurable {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry)
    (image_measurable : ∀ i, MeasurableSet (tubeImage data i)) (i : ℕ) :
    MeasurableSet (allocatedTubeImage data i) := by
  unfold allocatedTubeImage
  exact (image_measurable i).diff <|
    Finset.measurableSet_biUnion (Finset.range i) (fun j _ => image_measurable j)

theorem allocatedTubeImage_pairwise_disjoint {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry) :
    Pairwise (Function.onFun Disjoint (allocatedTubeImage data)) := by
  classical
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  change x ∈ tubeImage data i ∧ x ∉ ⋃ k ∈ Finset.range i, tubeImage data k at hxi
  change x ∈ tubeImage data j ∧ x ∉ ⋃ k ∈ Finset.range j, tubeImage data k at hxj
  rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
  · apply hxj.2
    refine Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨Finset.mem_range.2 hij_lt, hxi.1⟩⟩
  · apply hxi.2
    refine Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨Finset.mem_range.2 hji_lt, hxj.1⟩⟩

theorem iUnion_allocatedTubeImage_eq_iUnion_tubeImage {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry) :
    (⋃ i, allocatedTubeImage data i) = ⋃ i, tubeImage data i := by
  classical
  apply Set.Subset.antisymm
  · exact Set.iUnion_mono fun i => allocatedTubeImage_subset data i
  · intro x hx
    rcases Set.mem_iUnion.1 hx with ⟨i, hxi⟩
    let exists_index : ∃ k : ℕ, x ∈ tubeImage data k := ⟨i, hxi⟩
    let m : ℕ := Nat.find exists_index
    refine Set.mem_iUnion.2 ⟨m, ?_⟩
    constructor
    · exact Nat.find_spec exists_index
    · intro hprevious
      rcases Set.mem_iUnion.1 hprevious with ⟨k, hprevious⟩
      rcases Set.mem_iUnion.1 hprevious with ⟨hk, hxk⟩
      exact (not_le_of_gt (Finset.mem_range.1 hk))
        (Nat.find_min' exists_index hxk)

theorem allocatedTubeMass_nonneg {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry) (epsilon : ℝ) (i : ℕ) :
    0 ≤ allocatedTubeMass data epsilon i := by
  unfold allocatedTubeMass
  exact integral_nonneg_of_ae <|
    ae_restrict_of_ae (ae_of_all volume fun x => data.ambient_nonneg epsilon i x)

theorem allocatedTubeMass_le_tubeMass {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry) (epsilon : ℝ) (i : ℕ) :
    allocatedTubeMass data epsilon i ≤ tubeMass data epsilon i := by
  unfold allocatedTubeMass tubeMass
  apply integral_mono_measure
  · exact Measure.restrict_mono (allocatedTubeImage_subset data i) le_rfl
  · exact ae_restrict_of_ae (ae_of_all volume fun x => data.ambient_nonneg epsilon i x)
  · exact tubeImage_integrableOn data epsilon i

theorem rescaledTubeMass_nonneg {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (i : ℕ) :
    0 ≤ rescaledTubeMass data epsilon i := by
  unfold rescaledTubeMass
  apply div_nonneg
  · unfold tubeMass
    exact integral_nonneg_of_ae <|
      ae_restrict_of_ae (ae_of_all volume fun x => data.ambient_nonneg epsilon i x)
  · exact hepsilon.le

theorem rescaledAllocatedTubeMass_nonneg {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (i : ℕ) :
    0 ≤ rescaledAllocatedTubeMass data epsilon i := by
  unfold rescaledAllocatedTubeMass
  exact div_nonneg (allocatedTubeMass_nonneg data epsilon i) hepsilon.le

theorem rescaledAllocatedTubeMass_le_rescaledTubeMass {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (i : ℕ) :
    rescaledAllocatedTubeMass data epsilon i ≤ rescaledTubeMass data epsilon i := by
  unfold rescaledAllocatedTubeMass rescaledTubeMass
  exact div_le_div_of_nonneg_right (allocatedTubeMass_le_tubeMass data epsilon i) hepsilon.le

theorem tubeMass_nonneg {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry) (epsilon : ℝ) (i : ℕ) :
    0 ≤ tubeMass data epsilon i := by
  unfold tubeMass
  exact integral_nonneg_of_ae <|
    ae_restrict_of_ae (ae_of_all volume fun x => data.ambient_nonneg epsilon i x)

/-- One actual chart image obeys the intrinsic tube budget with the real
Gaussian normal factor.  This is a direct specialization of the true
change-of-variables theorem, not a definition of `tubeMass`. -/
theorem tubeMass_le_gaussianTubeBudget {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry) (i : ℕ)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (hcoordinate_bound : ∀ s ∈ data.tangentSet i, ∀ h ∈ Icc (-geometry.normalRadius i)
      (geometry.normalRadius i),
      |(data.derivative i (s, h)).det| * data.ambient epsilon i (data.chart i (s, h)) ≤
        data.tangential i s *
          Real.exp (-(‖data.residual i s h‖ ^ 2) / (2 * epsilon ^ 2))) :
    tubeMass data epsilon i ≤
      (2 * Real.sqrt (2 * Real.pi) * epsilon) * gaussianTubeBudget geometry i := by
  unfold tubeMass tubeImage tubeDomain
  exact integralOn_chartImage_le_gaussianTubeBudget_on_tangentSet
    (data.chart i) (data.derivative i) (data.ambient epsilon i) (data.tangential i)
    (data.residual i) (data.tangentSet i) geometry i epsilon
    (data.tangentSet_measurable i)
    (by simpa using data.derivative_ok i)
    (by simpa using data.injective i)
    (data.tangential_integrable i) (data.tangential_nonneg i) hepsilon
    (data.coordinate_integrable epsilon i) hcoordinate_bound
    (data.normal_lower i) (data.tangential_mass i)

/-- Once a real positive-noise coordinate bound is supplied for every chart,
the complete countable family of ambient tube masses is summable.  The only
summability input is the geometric `GaussianTubeCertificate`; no sequence of
ambient tube masses or chart envelopes is assumed summable. -/
theorem summable_tubeMass_of_gaussianTubeCertificate
    {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry)
    (certificate_budget_summable : Summable (gaussianTubeBudget geometry))
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (hcoordinate_bound : ∀ i s, s ∈ data.tangentSet i → ∀ h ∈ Icc (-geometry.normalRadius i)
      (geometry.normalRadius i),
      |(data.derivative i (s, h)).det| * data.ambient epsilon i (data.chart i (s, h)) ≤
        data.tangential i s *
          Real.exp (-(‖data.residual i s h‖ ^ 2) / (2 * epsilon ^ 2))) :
    Summable (tubeMass data epsilon) := by
  let normalFactor : ℝ := 2 * Real.sqrt (2 * Real.pi) * epsilon
  have hnormalFactor_nonneg : 0 ≤ normalFactor := by
    dsimp [normalFactor]
    positivity
  have hmajorant : Summable (fun i : ℕ =>
      normalFactor * gaussianTubeBudget geometry i) :=
    certificate_budget_summable.mul_left normalFactor
  apply hmajorant.of_nonneg_of_le (tubeMass_nonneg data epsilon)
  intro i
  simpa [normalFactor] using
    tubeMass_le_gaussianTubeBudget data i epsilon hepsilon
      (fun s hs h hh => hcoordinate_bound i s hs h hh)

/-- The actual chart-image COV bound is uniform after division by the natural
one-normal scale.  This is the non-tautological tightness estimate needed
before a countable posterior limit can be normalized: its right-hand side is
independent of `epsilon`. -/
theorem rescaledTubeMass_le_gaussianTubeBudget
    {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry) (i : ℕ)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (hcoordinate_bound : ∀ s ∈ data.tangentSet i, ∀ h ∈ Icc (-geometry.normalRadius i)
      (geometry.normalRadius i),
      |(data.derivative i (s, h)).det| * data.ambient epsilon i (data.chart i (s, h)) ≤
        data.tangential i s *
          Real.exp (-(‖data.residual i s h‖ ^ 2) / (2 * epsilon ^ 2))) :
    rescaledTubeMass data epsilon i ≤
      (2 * Real.sqrt (2 * Real.pi)) * gaussianTubeBudget geometry i := by
  unfold rescaledTubeMass
  apply (div_le_iff₀ hepsilon).2
  calc
    tubeMass data epsilon i ≤
        (2 * Real.sqrt (2 * Real.pi) * epsilon) * gaussianTubeBudget geometry i :=
      tubeMass_le_gaussianTubeBudget data i epsilon hepsilon hcoordinate_bound
    _ = ((2 * Real.sqrt (2 * Real.pi)) * gaussianTubeBudget geometry i) * epsilon := by
      ring

/-- A certificate controls the entire rescaled countable atlas uniformly at
each positive noise level.  Crucially, the summable majorant is intrinsic
geometry alone and contains no `epsilon`-indexed envelope. -/
theorem summable_rescaledTubeMass_of_gaussianTubeCertificate
    {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry)
    (certificate_budget_summable : Summable (gaussianTubeBudget geometry))
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (hcoordinate_bound : ∀ i s, s ∈ data.tangentSet i → ∀ h ∈ Icc (-geometry.normalRadius i)
      (geometry.normalRadius i),
      |(data.derivative i (s, h)).det| * data.ambient epsilon i (data.chart i (s, h)) ≤
        data.tangential i s *
          Real.exp (-(‖data.residual i s h‖ ^ 2) / (2 * epsilon ^ 2))) :
    Summable (rescaledTubeMass data epsilon) := by
  let normalConstant : ℝ := 2 * Real.sqrt (2 * Real.pi)
  have hmajorant : Summable (fun i : ℕ => normalConstant * gaussianTubeBudget geometry i) :=
    certificate_budget_summable.mul_left normalConstant
  apply hmajorant.of_nonneg_of_le (rescaledTubeMass_nonneg data hepsilon)
  intro i
  simpa [normalConstant] using
    rescaledTubeMass_le_gaussianTubeBudget data i epsilon hepsilon
      (fun s hs h hh => hcoordinate_bound i s hs h hh)

/-- Total scale-normalized chart mass is bounded by one fixed intrinsic
series.  Together with the preceding pointwise majorization this is the
uniform tail certificate used by a family of noise-indexed atlases: the same
right-hand summable sequence works for every positive `epsilon`. -/
theorem tsum_rescaledTubeMass_le_gaussianTubeBudget
    {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry)
    (certificate_budget_summable : Summable (gaussianTubeBudget geometry))
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (hcoordinate_bound : ∀ i s, s ∈ data.tangentSet i → ∀ h ∈ Icc (-geometry.normalRadius i)
      (geometry.normalRadius i),
      |(data.derivative i (s, h)).det| * data.ambient epsilon i (data.chart i (s, h)) ≤
        data.tangential i s *
          Real.exp (-(‖data.residual i s h‖ ^ 2) / (2 * epsilon ^ 2))) :
    ∑' i, rescaledTubeMass data epsilon i ≤
      (2 * Real.sqrt (2 * Real.pi)) * ∑' i, gaussianTubeBudget geometry i := by
  let normalConstant : ℝ := 2 * Real.sqrt (2 * Real.pi)
  have hrescaled : Summable (rescaledTubeMass data epsilon) :=
    summable_rescaledTubeMass_of_gaussianTubeCertificate
      data certificate_budget_summable epsilon hepsilon hcoordinate_bound
  have hmajorant : Summable (fun i : ℕ => normalConstant * gaussianTubeBudget geometry i) :=
    certificate_budget_summable.mul_left normalConstant
  calc
    ∑' i, rescaledTubeMass data epsilon i ≤
        ∑' i, normalConstant * gaussianTubeBudget geometry i :=
      hrescaled.tsum_le_tsum
        (fun i => by
          simpa [normalConstant] using
            rescaledTubeMass_le_gaussianTubeBudget data i epsilon hepsilon
              (fun s hs h hh => hcoordinate_bound i s hs h hh))
        hmajorant
    _ = normalConstant * ∑' i, gaussianTubeBudget geometry i := tsum_mul_left
    _ = (2 * Real.sqrt (2 * Real.pi)) * ∑' i, gaussianTubeBudget geometry i := by rfl

/-- Every finite/head-versus-tail split of the rescaled true chart masses is
controlled by the *same* tail of the intrinsic budget.  The bound has no
dependence on `epsilon` beyond the verified positive-noise chart hypotheses,
which is the uniformity needed for a two-scale exhaustion. -/
theorem rescaledTubeMass_tail_le_geometricTail
    {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry)
    (certificate_budget_summable : Summable (gaussianTubeBudget geometry))
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (hcoordinate_bound : ∀ i s, s ∈ data.tangentSet i → ∀ h ∈ Icc (-geometry.normalRadius i)
      (geometry.normalRadius i),
      |(data.derivative i (s, h)).det| * data.ambient epsilon i (data.chart i (s, h)) ≤
        data.tangential i s *
          Real.exp (-(‖data.residual i s h‖ ^ 2) / (2 * epsilon ^ 2)))
    (N : ℕ) :
    ∑' i : ℕ, rescaledTubeMass data epsilon (i + N) ≤
      ∑' i : ℕ, (2 * Real.sqrt (2 * Real.pi)) * gaussianTubeBudget geometry (i + N) := by
  let normalConstant : ℝ := 2 * Real.sqrt (2 * Real.pi)
  have hrescaled : Summable (rescaledTubeMass data epsilon) :=
    summable_rescaledTubeMass_of_gaussianTubeCertificate
      data certificate_budget_summable epsilon hepsilon hcoordinate_bound
  have hrescaled_tail : Summable (fun i : ℕ => rescaledTubeMass data epsilon (i + N)) := by
    simpa [Function.comp_def] using hrescaled.comp_injective
      (show Function.Injective (fun i : ℕ => i + N) from fun i j hij => Nat.add_right_cancel hij)
  have hmajorant : Summable (fun i : ℕ => normalConstant * gaussianTubeBudget geometry i) :=
    certificate_budget_summable.mul_left normalConstant
  have hmajorant_tail : Summable (fun i : ℕ => normalConstant * gaussianTubeBudget geometry (i + N)) := by
    simpa [Function.comp_def] using hmajorant.comp_injective
      (show Function.Injective (fun i : ℕ => i + N) from fun i j hij => Nat.add_right_cancel hij)
  calc
    ∑' i : ℕ, rescaledTubeMass data epsilon (i + N) ≤
        ∑' i : ℕ, normalConstant * gaussianTubeBudget geometry (i + N) :=
      hrescaled_tail.tsum_le_tsum
        (fun i => by
          simpa [normalConstant] using
            rescaledTubeMass_le_gaussianTubeBudget data (i + N) epsilon hepsilon
              (fun s hs h hh => hcoordinate_bound (i + N) s hs h hh))
        hmajorant_tail
    _ = ∑' i : ℕ, (2 * Real.sqrt (2 * Real.pi)) * gaussianTubeBudget geometry (i + N) := by
      rfl

/-- The canonical allocation upgrades the raw-chart tail certificate to an
actual disjoint-posterior tail certificate.  This is the estimate used after
the finite fixed head has been peeled off: overlapping charts cannot be
counted twice, yet the same intrinsic geometric tail still controls what is
left. -/
theorem rescaledAllocatedTubeMass_tail_le_geometricTail
    {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry)
    (certificate_budget_summable : Summable (gaussianTubeBudget geometry))
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (hcoordinate_bound : ∀ i s, s ∈ data.tangentSet i → ∀ h ∈ Icc (-geometry.normalRadius i)
      (geometry.normalRadius i),
      |(data.derivative i (s, h)).det| * data.ambient epsilon i (data.chart i (s, h)) ≤
        data.tangential i s *
          Real.exp (-(‖data.residual i s h‖ ^ 2) / (2 * epsilon ^ 2)))
    (N : ℕ) :
    ∑' i : ℕ, rescaledAllocatedTubeMass data epsilon (i + N) ≤
      ∑' i : ℕ, (2 * Real.sqrt (2 * Real.pi)) * gaussianTubeBudget geometry (i + N) := by
  have hraw : Summable (rescaledTubeMass data epsilon) :=
    summable_rescaledTubeMass_of_gaussianTubeCertificate
      data certificate_budget_summable epsilon hepsilon hcoordinate_bound
  have hallocated : Summable (rescaledAllocatedTubeMass data epsilon) :=
    hraw.of_nonneg_of_le
      (rescaledAllocatedTubeMass_nonneg data hepsilon)
      (rescaledAllocatedTubeMass_le_rescaledTubeMass data hepsilon)
  have hallocated_tail : Summable (fun i : ℕ => rescaledAllocatedTubeMass data epsilon (i + N)) := by
    simpa [Function.comp_def] using hallocated.comp_injective
      (show Function.Injective (fun i : ℕ => i + N) from fun i j hij => Nat.add_right_cancel hij)
  have hraw_tail : Summable (fun i : ℕ => rescaledTubeMass data epsilon (i + N)) := by
    simpa [Function.comp_def] using hraw.comp_injective
      (show Function.Injective (fun i : ℕ => i + N) from fun i j hij => Nat.add_right_cancel hij)
  calc
    ∑' i : ℕ, rescaledAllocatedTubeMass data epsilon (i + N) ≤
        ∑' i : ℕ, rescaledTubeMass data epsilon (i + N) :=
      hallocated_tail.tsum_le_tsum
        (fun i => rescaledAllocatedTubeMass_le_rescaledTubeMass data hepsilon (i + N))
        hraw_tail
    _ ≤ ∑' i : ℕ, (2 * Real.sqrt (2 * Real.pi)) * gaussianTubeBudget geometry (i + N) :=
      rescaledTubeMass_tail_le_geometricTail data certificate_budget_summable epsilon hepsilon
        hcoordinate_bound N

/-- The actual disjoint tail remaining after the first `N` chart allocations
have been retained. -/
def rescaledAllocatedTail {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry) (epsilon : ℝ) (N : ℕ) : ℝ :=
  ∑' i : ℕ, rescaledAllocatedTubeMass data epsilon (i + N)

/-- The intrinsic tail budget that is independent of the positive refresh. -/
def gaussianTubeBudgetTail (geometry : GaussianTubeGeometry) (N : ℕ) : ℝ :=
  ∑' i : ℕ, (2 * Real.sqrt (2 * Real.pi)) * gaussianTubeBudget geometry (i + N)

theorem rescaledAllocatedTail_nonneg {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (N : ℕ) :
    0 ≤ rescaledAllocatedTail data epsilon N := by
  unfold rescaledAllocatedTail
  exact tsum_nonneg fun i => rescaledAllocatedTubeMass_nonneg data hepsilon (i + N)

/-- Packaged version of the actual allocated-tail estimate.  Its left side is
the tail of globally allocated chart mass, not the sum of overlapping local
chart bounds. -/
theorem rescaledAllocatedTail_le_gaussianTubeBudgetTail
    {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry)
    (certificate_budget_summable : Summable (gaussianTubeBudget geometry))
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (hcoordinate_bound : ∀ i s, s ∈ data.tangentSet i → ∀ h ∈ Icc (-geometry.normalRadius i)
      (geometry.normalRadius i),
      |(data.derivative i (s, h)).det| * data.ambient epsilon i (data.chart i (s, h)) ≤
        data.tangential i s *
          Real.exp (-(‖data.residual i s h‖ ^ 2) / (2 * epsilon ^ 2)))
    (N : ℕ) :
    rescaledAllocatedTail data epsilon N ≤ gaussianTubeBudgetTail geometry N := by
  simpa [rescaledAllocatedTail, gaussianTubeBudgetTail] using
    rescaledAllocatedTubeMass_tail_le_geometricTail data certificate_budget_summable
      epsilon hepsilon hcoordinate_bound N

theorem gaussianTubeBudgetTail_tendsto_zero
    (geometry : GaussianTubeGeometry)
    (certificate_budget_summable : Summable (gaussianTubeBudget geometry)) :
    Tendsto (gaussianTubeBudgetTail geometry) atTop (𝓝 0) := by
  unfold gaussianTubeBudgetTail
  exact tendsto_tsum_nat_add_of_summable
    (fun i : ℕ => (2 * Real.sqrt (2 * Real.pi)) * gaussianTubeBudget geometry i)
    (certificate_budget_summable.mul_left _)

/-- The geometric right-hand side in the preceding tail estimate vanishes as
the finite exhaustion grows.  This is the certified `N`-then-`epsilon`
order available to a later two-scale posterior proof. -/
theorem tendsto_geometricTail_zero
    (geometry : GaussianTubeGeometry)
    (certificate_budget_summable : Summable (gaussianTubeBudget geometry)) :
    Tendsto (fun N : ℕ =>
      ∑' i : ℕ, (2 * Real.sqrt (2 * Real.pi)) * gaussianTubeBudget geometry (i + N))
      atTop (𝓝 0) := by
  exact tendsto_tsum_nat_add_of_summable
    (fun i : ℕ => (2 * Real.sqrt (2 * Real.pi)) * gaussianTubeBudget geometry i)
    (certificate_budget_summable.mul_left _)

/-- A measurable disjoint atlas turns its literal chart-image masses into the
mass of the covered ambient region.  This is the precise place where
``countably many local estimates'' becomes a statement about an actual
measure, rather than a formal sum of branch coefficients.  It deliberately
requires equality with one global ambient density on each image; indexed
densities alone cannot justify a global posterior claim. -/
theorem integralOn_iUnion_tubeImage_eq_tsum_tubeMass
    {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry)
    (epsilon : ℝ)
    (globalAmbient : ℝ × ℝ → ℝ)
    (image_measurable : ∀ i, MeasurableSet (tubeImage data i))
    (image_pairwise_disjoint : Pairwise (Function.onFun Disjoint (tubeImage data)))
    (ambient_agrees : ∀ i x, x ∈ tubeImage data i → globalAmbient x = data.ambient epsilon i x)
    (global_integrable : IntegrableOn globalAmbient (⋃ i, tubeImage data i) volume) :
    ∫ x in (⋃ i, tubeImage data i), globalAmbient x ∂volume = ∑' i, tubeMass data epsilon i := by
  rw [integral_iUnion image_measurable image_pairwise_disjoint global_integrable]
  apply tsum_congr
  intro i
  unfold tubeMass
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (image_measurable i)] with x hx
  exact ambient_agrees i x hx

/-- Quantitative form of the actual-atlas bridge.  Under a real global-density
identification and literal measurable disjointness, the covered likelihood
mass is controlled by the sum of the intrinsic Gaussian tube budgets.  No
posterior normalization, chart-envelope sequence, or limit law is assumed.

For genuine overlapping atlases the required partition-of-unity/multiplicity
argument must be established before applying this theorem; silently replacing
overlap by disjointness would change the theorem. -/
theorem integralOn_iUnion_tubeImage_le_gaussianTubeBudget
    {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry)
    (epsilon : ℝ)
    (globalAmbient : ℝ × ℝ → ℝ)
    (image_measurable : ∀ i, MeasurableSet (tubeImage data i))
    (image_pairwise_disjoint : Pairwise (Function.onFun Disjoint (tubeImage data)))
    (ambient_agrees : ∀ i x, x ∈ tubeImage data i → globalAmbient x = data.ambient epsilon i x)
    (global_integrable : IntegrableOn globalAmbient (⋃ i, tubeImage data i) volume)
    (certificate_budget_summable : Summable (gaussianTubeBudget geometry))
    (hepsilon : 0 < epsilon)
    (hcoordinate_bound : ∀ i s, s ∈ data.tangentSet i → ∀ h ∈ Icc (-geometry.normalRadius i)
      (geometry.normalRadius i),
      |(data.derivative i (s, h)).det| * data.ambient epsilon i (data.chart i (s, h)) ≤
        data.tangential i s *
          Real.exp (-(‖data.residual i s h‖ ^ 2) / (2 * epsilon ^ 2))) :
    ∫ x in (⋃ i, tubeImage data i), globalAmbient x ∂volume ≤
      (2 * Real.sqrt (2 * Real.pi) * epsilon) *
        ∑' i, gaussianTubeBudget geometry i := by
  let normalFactor : ℝ := 2 * Real.sqrt (2 * Real.pi) * epsilon
  have hnormal_nonneg : 0 ≤ normalFactor := by
    dsimp [normalFactor]
    positivity
  have htube_summable : Summable (tubeMass data epsilon) :=
    summable_tubeMass_of_gaussianTubeCertificate data certificate_budget_summable epsilon hepsilon
      hcoordinate_bound
  have hscaled_summable : Summable (fun i : ℕ => normalFactor * gaussianTubeBudget geometry i) :=
    certificate_budget_summable.mul_left normalFactor
  rw [integralOn_iUnion_tubeImage_eq_tsum_tubeMass data epsilon globalAmbient image_measurable
    image_pairwise_disjoint ambient_agrees global_integrable]
  calc
    ∑' i, tubeMass data epsilon i ≤ ∑' i, normalFactor * gaussianTubeBudget geometry i :=
      htube_summable.tsum_le_tsum
        (fun i => tubeMass_le_gaussianTubeBudget data i epsilon hepsilon
          (fun s hs h hh => hcoordinate_bound i s hs h hh))
        hscaled_summable
    _ = normalFactor * ∑' i, gaussianTubeBudget geometry i := tsum_mul_left
    _ = (2 * Real.sqrt (2 * Real.pi) * epsilon) *
        ∑' i, gaussianTubeBudget geometry i := by rfl

/-- Exact global reassembly for a measurable atlas with arbitrary overlap.
Rather than assume charts are disjoint, the proof assigns a point to its
least-indexed chart.  The assigned pieces are measurable and disjoint by
construction, while their union is exactly the original atlas union. -/
theorem integralOn_iUnion_tubeImage_eq_tsum_allocatedTubeMass
    {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry)
    (epsilon : ℝ)
    (globalAmbient : ℝ × ℝ → ℝ)
    (image_measurable : ∀ i, MeasurableSet (tubeImage data i))
    (ambient_agrees : ∀ i x, x ∈ tubeImage data i → globalAmbient x = data.ambient epsilon i x)
    (global_integrable : IntegrableOn globalAmbient (⋃ i, tubeImage data i) volume) :
    ∫ x in (⋃ i, tubeImage data i), globalAmbient x ∂volume =
      ∑' i, allocatedTubeMass data epsilon i := by
  have hglobal_allocated : IntegrableOn globalAmbient
      (⋃ i, allocatedTubeImage data i) volume := by
    rw [iUnion_allocatedTubeImage_eq_iUnion_tubeImage data]
    exact global_integrable
  rw [← iUnion_allocatedTubeImage_eq_iUnion_tubeImage data]
  rw [integral_iUnion
    (fun i => allocatedTubeImage_measurable data image_measurable i)
    (allocatedTubeImage_pairwise_disjoint data) hglobal_allocated]
  apply tsum_congr
  intro i
  unfold allocatedTubeMass
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (allocatedTubeImage_measurable data image_measurable i)] with x hx
  exact ambient_agrees i x (allocatedTubeImage_subset data i hx)

/-- The countable Gaussian tube budget controls the actual mass of an
overlapping measurable atlas.  This is the usable global P1 mass bridge:
real images, real density, true COV, and a canonical overlap allocation all
remain visible.  What it does *not* provide is the separate near-level
complement estimate or the local asymptotic expansion needed for a full
posterior-law limit. -/
theorem integralOn_iUnion_tubeImage_le_gaussianTubeBudget_of_measurableAtlas
    {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry)
    (epsilon : ℝ)
    (globalAmbient : ℝ × ℝ → ℝ)
    (image_measurable : ∀ i, MeasurableSet (tubeImage data i))
    (ambient_agrees : ∀ i x, x ∈ tubeImage data i → globalAmbient x = data.ambient epsilon i x)
    (global_integrable : IntegrableOn globalAmbient (⋃ i, tubeImage data i) volume)
    (certificate_budget_summable : Summable (gaussianTubeBudget geometry))
    (hepsilon : 0 < epsilon)
    (hcoordinate_bound : ∀ i s, s ∈ data.tangentSet i → ∀ h ∈ Icc (-geometry.normalRadius i)
      (geometry.normalRadius i),
      |(data.derivative i (s, h)).det| * data.ambient epsilon i (data.chart i (s, h)) ≤
        data.tangential i s *
          Real.exp (-(‖data.residual i s h‖ ^ 2) / (2 * epsilon ^ 2))) :
    ∫ x in (⋃ i, tubeImage data i), globalAmbient x ∂volume ≤
      (2 * Real.sqrt (2 * Real.pi) * epsilon) *
        ∑' i, gaussianTubeBudget geometry i := by
  let normalFactor : ℝ := 2 * Real.sqrt (2 * Real.pi) * epsilon
  have htube_summable : Summable (tubeMass data epsilon) :=
    summable_tubeMass_of_gaussianTubeCertificate data certificate_budget_summable epsilon hepsilon
      hcoordinate_bound
  have hallocated_summable : Summable (allocatedTubeMass data epsilon) :=
    htube_summable.of_nonneg_of_le (allocatedTubeMass_nonneg data epsilon)
      (allocatedTubeMass_le_tubeMass data epsilon)
  have hscaled_summable : Summable (fun i : ℕ => normalFactor * gaussianTubeBudget geometry i) :=
    certificate_budget_summable.mul_left normalFactor
  rw [integralOn_iUnion_tubeImage_eq_tsum_allocatedTubeMass data epsilon globalAmbient
    image_measurable ambient_agrees global_integrable]
  calc
    ∑' i, allocatedTubeMass data epsilon i ≤ ∑' i, tubeMass data epsilon i :=
      hallocated_summable.tsum_le_tsum (allocatedTubeMass_le_tubeMass data epsilon) htube_summable
    _ ≤ ∑' i, normalFactor * gaussianTubeBudget geometry i :=
      htube_summable.tsum_le_tsum
        (fun i => tubeMass_le_gaussianTubeBudget data i epsilon hepsilon
          (fun s hs h hh => hcoordinate_bound i s hs h hh))
        hscaled_summable
    _ = normalFactor * ∑' i, gaussianTubeBudget geometry i := tsum_mul_left
    _ = (2 * Real.sqrt (2 * Real.pi) * epsilon) *
        ∑' i, gaussianTubeBudget geometry i := by rfl

/-- Global version of the scale-normalized atlas estimate.  A real density
covered by a measurable overlapping countable atlas has a bound which is
uniform in the small Gaussian normal scale after division by `epsilon`.
This is a genuine uniform-integrability/tightness input, not merely
summability at one frozen noise value. -/
theorem rescaled_integralOn_iUnion_tubeImage_le_gaussianTubeBudget_of_measurableAtlas
    {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry)
    (epsilon : ℝ)
    (globalAmbient : ℝ × ℝ → ℝ)
    (image_measurable : ∀ i, MeasurableSet (tubeImage data i))
    (ambient_agrees : ∀ i x, x ∈ tubeImage data i → globalAmbient x = data.ambient epsilon i x)
    (global_integrable : IntegrableOn globalAmbient (⋃ i, tubeImage data i) volume)
    (certificate_budget_summable : Summable (gaussianTubeBudget geometry))
    (hepsilon : 0 < epsilon)
    (hcoordinate_bound : ∀ i s, s ∈ data.tangentSet i → ∀ h ∈ Icc (-geometry.normalRadius i)
      (geometry.normalRadius i),
      |(data.derivative i (s, h)).det| * data.ambient epsilon i (data.chart i (s, h)) ≤
        data.tangential i s *
          Real.exp (-(‖data.residual i s h‖ ^ 2) / (2 * epsilon ^ 2))) :
    (∫ x in (⋃ i, tubeImage data i), globalAmbient x ∂volume) / epsilon ≤
      (2 * Real.sqrt (2 * Real.pi)) * ∑' i, gaussianTubeBudget geometry i := by
  apply (div_le_iff₀ hepsilon).2
  calc
    ∫ x in (⋃ i, tubeImage data i), globalAmbient x ∂volume ≤
        (2 * Real.sqrt (2 * Real.pi) * epsilon) *
          ∑' i, gaussianTubeBudget geometry i :=
      integralOn_iUnion_tubeImage_le_gaussianTubeBudget_of_measurableAtlas
        data epsilon globalAmbient image_measurable ambient_agrees global_integrable
        certificate_budget_summable hepsilon hcoordinate_bound
    _ = ((2 * Real.sqrt (2 * Real.pi)) *
        ∑' i, gaussianTubeBudget geometry i) * epsilon := by ring

end

end VPSP.P1CountablePlanarTubeMass

#print axioms VPSP.P1CountablePlanarTubeMass.tubeMass_nonneg
#print axioms VPSP.P1CountablePlanarTubeMass.tubeMass_le_gaussianTubeBudget
#print axioms VPSP.P1CountablePlanarTubeMass.summable_tubeMass_of_gaussianTubeCertificate
#print axioms VPSP.P1CountablePlanarTubeMass.rescaledTubeMass_le_gaussianTubeBudget
#print axioms VPSP.P1CountablePlanarTubeMass.summable_rescaledTubeMass_of_gaussianTubeCertificate
#print axioms VPSP.P1CountablePlanarTubeMass.tsum_rescaledTubeMass_le_gaussianTubeBudget
#print axioms VPSP.P1CountablePlanarTubeMass.rescaledTubeMass_tail_le_geometricTail
#print axioms VPSP.P1CountablePlanarTubeMass.rescaledAllocatedTubeMass_tail_le_geometricTail
#print axioms VPSP.P1CountablePlanarTubeMass.rescaledAllocatedTail_le_gaussianTubeBudgetTail
#print axioms VPSP.P1CountablePlanarTubeMass.gaussianTubeBudgetTail_tendsto_zero
#print axioms VPSP.P1CountablePlanarTubeMass.tendsto_geometricTail_zero
#print axioms VPSP.P1CountablePlanarTubeMass.integralOn_iUnion_tubeImage_eq_tsum_tubeMass
#print axioms VPSP.P1CountablePlanarTubeMass.integralOn_iUnion_tubeImage_le_gaussianTubeBudget
#print axioms VPSP.P1CountablePlanarTubeMass.integralOn_iUnion_tubeImage_eq_tsum_allocatedTubeMass
#print axioms VPSP.P1CountablePlanarTubeMass.integralOn_iUnion_tubeImage_le_gaussianTubeBudget_of_measurableAtlas
#print axioms VPSP.P1CountablePlanarTubeMass.rescaled_integralOn_iUnion_tubeImage_le_gaussianTubeBudget_of_measurableAtlas
#print axioms VPSP.P1CountablePlanarTubeMass.QuadraticPlanarTubeRefinement.gaussianTubeBudget_effective_le_coupledBudget
#print axioms VPSP.P1CountablePlanarTubeMass.QuadraticPlanarTubeRefinement.summable_effectiveBudget_of_summableCoupledBudget
