import Research.NoiseSelectedRectification.RadialTwistCorePushforward
import Research.NoiseSelectedRectification.RadialTwistDissipation
import Research.NoiseSelectedRectification.RadialTwistCausticLaw
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Core-image overlap for the radial-twist interpolation

This file is the counterexample-first part of LC2.  At midpoint time, the
first caustic circle lies strictly outside the quantitative injective core but
maps to the origin, while the origin also has a core preimage.  Thus the exact
core image is not separated from the image of the core complement.

The pointwise overlap alone is null and must not be advertised as a density
contribution.  The later neighborhood theorem strengthens it to a positive
Gaussian-mass overlap source.
-/

namespace VPSP.RadialTwistCoreOverlap

open Set Filter MeasureTheory
open scoped Topology
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistDissipation
open VPSP.RadialTwistCoreJacobian
open VPSP.RadialTwistCoreInjectivity
open VPSP.RadialTwistCoreInverse
open VPSP.RadialTwistCorePosteriorGate
open VPSP.RadialTwistCorePushforward
open VPSP.RadialTwistCausticLaw

noncomputable section

/-- The older midpoint notation is definitionally the midpoint time slice of
the straight interpolation. -/
theorem straightInterpolation_half_eq_midpointInterpolation (κ : ℝ) (z : ℝ × ℝ) :
    straightInterpolation κ (1 / 2 : ℝ) z = midpointInterpolation κ z := by
  ext <;>
    simp [straightInterpolation, midpointInterpolation, smul_eq_mul] <;>
    ring

@[simp] theorem straightInterpolation_origin (κ t : ℝ) :
    straightInterpolation κ t (0, 0) = (0, 0) := by
  simp [straightInterpolation, affineRadialTwist, radialTwist, rotate]

/-- The origin belongs to the quantitative core under the same nondegenerate
small-angle hypotheses used by LC2. -/
theorem origin_mem_radialCore
    {κ α : ℝ} (_hκ : 0 < κ) (hκsmall : 4 * |κ| ≤ α) :
    (0, 0) ∈ radialCore κ α := by
  have hα : 0 ≤ α := le_trans (mul_nonneg (by norm_num) (abs_nonneg κ)) hκsmall
  have hdiv : 0 ≤ α / |κ| := div_nonneg hα (abs_nonneg κ)
  change (0 : ℝ) ^ 2 + 0 ^ 2 ≤ 4 + α / |κ|
  norm_num
  linarith

/-- The first positive caustic point is strictly outside the LC2 core whenever
`alpha < pi`. -/
theorem positiveCausticPointX_not_mem_radialCore
    {κ α : ℝ} (hκ : 0 < κ) (hαπ : α < Real.pi) :
    positiveCausticPointX κ ∉ radialCore κ α := by
  rw [radialCore]
  change ¬radiusSquared (positiveCausticPointX κ) ≤ 4 + α / |κ|
  rw [positiveCausticPointX_radiusSquared hκ, abs_of_pos hκ]
  have hdiv : α / κ < Real.pi / κ := (div_lt_div_iff_of_pos_right hκ).2 hαπ
  linarith

/-- Every point of the first positive caustic circle lies outside the core
and maps to the origin at midpoint time. -/
theorem positive_caustic_circle_outside_core_maps_origin
    {κ α : ℝ} (hκ : 0 < κ) (hαπ : α < Real.pi)
    {z : ℝ × ℝ} (hz : radiusSquared z = 4 + Real.pi / κ) :
    z ∉ radialCore κ α ∧
      straightInterpolation κ (1 / 2 : ℝ) z = (0, 0) := by
  constructor
  · rw [radialCore]
    change ¬radiusSquared z ≤ 4 + α / |κ|
    rw [hz, abs_of_pos hκ]
    have hdiv : α / κ < Real.pi / κ := (div_lt_div_iff_of_pos_right hκ).2 hαπ
    linarith
  · rw [straightInterpolation_half_eq_midpointInterpolation]
    exact positive_twist_midpoint_collapses_circle hκ z hz

/-- The origin is in the exact core image but also has an explicit preimage
outside the core.  This is the minimal overlap counterexample. -/
theorem exists_outside_core_preimage_in_exact_core_image
    {κ α : ℝ}
    (hκ : 0 < κ)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18) :
    ∃ x : ℝ × ℝ,
      x ∉ radialCore κ α ∧
      straightInterpolation κ (1 / 2 : ℝ) x = (0, 0) ∧
      (0, 0) ∈ radialCoreImage κ α (1 / 2 : ℝ) := by
  have hαπ : α < Real.pi := by
    have hπ : (1 / 18 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
    exact hα.trans hπ
  refine ⟨positiveCausticPointX κ,
    positiveCausticPointX_not_mem_radialCore hκ hαπ, ?_, ?_⟩
  · exact (positive_caustic_circle_outside_core_maps_origin hκ hαπ
      (positiveCausticPointX_radiusSquared hκ)).2
  · exact ⟨(0, 0), origin_mem_radialCore hκ hκsmall,
      straightInterpolation_origin κ (1 / 2 : ℝ)⟩

/-- The overlap has two distinct preimages, one inside and one outside the
core, so the core inverse cannot enumerate all midpoint preimages. -/
theorem exists_distinct_core_and_outside_preimages
    {κ α : ℝ}
    (hκ : 0 < κ)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18) :
    ∃ xCore xOutside : ℝ × ℝ,
      xCore ∈ radialCore κ α ∧
      xOutside ∉ radialCore κ α ∧
      xCore ≠ xOutside ∧
      straightInterpolation κ (1 / 2 : ℝ) xCore =
        straightInterpolation κ (1 / 2 : ℝ) xOutside := by
  have hoverlap := exists_outside_core_preimage_in_exact_core_image hκ hκsmall hα
  rcases hoverlap with ⟨xOutside, hxOutside, hmap, _⟩
  refine ⟨(0, 0), xOutside, origin_mem_radialCore hκ hκsmall,
    hxOutside, ?_, ?_⟩
  · intro heq
    subst xOutside
    exact hxOutside (origin_mem_radialCore hκ hκsmall)
  · rw [straightInterpolation_origin, hmap]

/-- The outside caustic branch is singular at the overlap point.  Hence this
single circle proves multibranch geometry, not by itself a positive density
term. -/
theorem straightInterpolationDerivative_det_zero_on_positive_caustic
    {κ : ℝ} (hκ : 0 < κ) {z : ℝ × ℝ}
    (hz : radiusSquared z = 4 + Real.pi / κ) :
    (straightInterpolationDerivative κ (1 / 2 : ℝ) z).det = 0 := by
  rw [straightInterpolationDerivative_det]
  have hangle := positive_twist_caustic_angle hκ
  unfold affineJacobianTrace
  rw [hz, hangle]
  simp
  ring

/-! ## Positive-mass overlap

The inverse-function theorem at the core origin shows that the exact core
image contains a neighborhood of the origin.  Continuity at an outside
caustic point then pulls that neighborhood back to a neighborhood lying in
the core complement.  Because the Gaussian density is strictly positive,
this source overlap has positive Gaussian mass.
-/

theorem hasStrictFDerivAt_affineRadialTwist (κ : ℝ) (z : ℝ × ℝ) :
    HasStrictFDerivAt (affineRadialTwist κ)
      (affineRadialTwistDerivative κ z) z := by
  have hfst : HasStrictFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasStrictFDerivAt_fst
  have hsnd : HasStrictFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasStrictFDerivAt_snd
  have hθ := (((hfst.pow 2).add (hsnd.pow 2)).sub_const 4).const_mul κ
  have hcos := (Real.hasStrictDerivAt_cos
    (κ * (z.1 ^ 2 + z.2 ^ 2 - 4))).comp_hasStrictFDerivAt z hθ
  have hsin := (Real.hasStrictDerivAt_sin
    (κ * (z.1 ^ 2 + z.2 ^ 2 - 4))).comp_hasStrictFDerivAt z hθ
  have hfirst := (hcos.mul hfst).sub (hsin.mul hsnd)
  have hsecond := (hsin.mul hfst).add (hcos.mul hsnd)
  unfold affineRadialTwist affineRadialTwistDerivative affineProfile radialTwist
    rotate radiusSquared
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert HasStrictFDerivAt.prodMk hfirst hsecond using 1 <;> try rfl
  ext <;> simp <;> ring

theorem hasStrictFDerivAt_straightInterpolation (κ t : ℝ) (z : ℝ × ℝ) :
    HasStrictFDerivAt (straightInterpolation κ t)
      (straightInterpolationDerivative κ t z) z := by
  have hid : HasStrictFDerivAt (fun w : ℝ × ℝ => (1 - t) • w)
      ((1 - t) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) z :=
    (hasStrictFDerivAt_id z).const_smul (1 - t)
  have htwist : HasStrictFDerivAt (fun w : ℝ × ℝ => t • affineRadialTwist κ w)
      (t • affineRadialTwistDerivative κ z) z :=
    (hasStrictFDerivAt_affineRadialTwist κ z).const_smul t
  have hsum := hid.add htwist
  unfold straightInterpolation straightInterpolationDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert hsum using 1 <;> try rfl
  ext <;>
    simp [affineRadialTwistDerivative, Matrix.toLin_finTwoProd_toContinuousLinearMap]

/-- The core contains a neighborhood of the origin. -/
theorem radialCore_mem_nhds_origin
    {κ α : ℝ} (_hκ : 0 < κ) (hκsmall : 4 * |κ| ≤ α) :
    radialCore κ α ∈ 𝓝 (0, 0) := by
  have hα : 0 ≤ α := le_trans (mul_nonneg (by norm_num) (abs_nonneg κ)) hκsmall
  have hthreshold : 0 < 4 + α / |κ| := by
    have : 0 ≤ α / |κ| := div_nonneg hα (abs_nonneg κ)
    linarith
  let U : Set (ℝ × ℝ) := {z | radiusSquared z < 4 + α / |κ|}
  have hUopen : IsOpen U := by
    dsimp [U]
    exact isOpen_lt (by unfold radiusSquared; fun_prop) continuous_const
  have hzeroU : (0, 0) ∈ U := by
    dsimp [U, radiusSquared]
    norm_num
    exact hthreshold
  exact mem_of_superset (hUopen.mem_nhds hzeroU) fun x hx => by
    change radiusSquared x ≤ 4 + α / |κ|
    exact le_of_lt hx

/-- At midpoint time the derivative at the origin is invertible on the LC2
parameter range. -/
theorem straightInterpolationDerivative_det_pos_at_origin
    {κ α : ℝ}
    (hκ : 0 < κ)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18) :
    0 < (straightInterpolationDerivative κ (1 / 2 : ℝ) (0, 0)).det := by
  exact straightInterpolationDerivative_det_pos_on_core
    (ne_of_gt hκ) hκsmall (origin_mem_radialCore hκ hκsmall)
    (by linarith) (by norm_num) (by norm_num)

/-- The exact core image contains a full neighborhood of the origin.  This is
stronger than merely exhibiting the origin as an image point. -/
theorem radialCoreImage_mem_nhds_origin
    {κ α : ℝ}
    (hκ : 0 < κ)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18) :
    radialCoreImage κ α (1 / 2 : ℝ) ∈ 𝓝 (0, 0) := by
  let D : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    straightInterpolationDerivative κ (1 / 2 : ℝ) (0, 0)
  have hdet : D.det ≠ 0 := ne_of_gt
    (straightInterpolationDerivative_det_pos_at_origin hκ hκsmall hα)
  have hunit : IsUnit D.toLinearMap.det := isUnit_iff_ne_zero.mpr hdet
  let eLin : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    LinearMap.equivOfIsUnitDet hunit
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := eLin.toContinuousLinearEquiv
  have he : (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) = D := by
    apply ContinuousLinearMap.ext
    intro z
    exact LinearMap.equivOfIsUnitDet_apply hunit z
  have hstrict : HasStrictFDerivAt
      (straightInterpolation κ (1 / 2 : ℝ))
      (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) (0, 0) := by
    rw [he]
    exact hasStrictFDerivAt_straightInterpolation κ (1 / 2 : ℝ) (0, 0)
  have hright := hstrict.eventually_right_inverse
  have hinvCore : ∀ᶠ y in 𝓝 (0, 0),
      radiusSquared
        (hstrict.localInverse (straightInterpolation κ (1 / 2 : ℝ)) e (0, 0) y) ≤
          4 + α / |κ| := by
    simpa only [straightInterpolation_origin] using
      hstrict.localInverse_tendsto.eventually
        (radialCore_mem_nhds_origin hκ hκsmall)
  have hright' : ∀ᶠ y in 𝓝 (0, 0),
      straightInterpolation κ (1 / 2 : ℝ)
        (hstrict.localInverse (straightInterpolation κ (1 / 2 : ℝ)) e (0, 0) y) = y := by
    simpa only [straightInterpolation_origin] using hright
  filter_upwards [hright', hinvCore] with y hyRight hyCore
  refine ⟨hstrict.localInverse (straightInterpolation κ (1 / 2 : ℝ)) e (0, 0) y,
    ?_, hyRight⟩
  exact hyCore

/-- The core is closed, so an outside point has an outside neighborhood. -/
theorem isClosed_radialCore (κ α : ℝ) : IsClosed (radialCore κ α) := by
  unfold radialCore
  exact isClosed_le (by unfold radiusSquared; fun_prop) continuous_const

theorem continuous_straightInterpolation (κ t : ℝ) :
    Continuous (straightInterpolation κ t) :=
  continuous_iff_continuousAt.mpr fun z =>
    (hasFDerivAt_straightInterpolation κ t z).continuousAt

/-- Source points outside the core whose midpoint images lie in the exact
core image. -/
def outsideCoreOverlapSource (κ α : ℝ) : Set (ℝ × ℝ) :=
  (radialCore κ α)ᶜ ∩
    straightInterpolation κ (1 / 2 : ℝ) ⁻¹'
      radialCoreImage κ α (1 / 2 : ℝ)

/-- The outside-overlap source contains a neighborhood of the explicit first
caustic point.  This upgrades the caustic-circle coincidence from a null
pointwise obstruction to a robust overlap. -/
theorem outsideCoreOverlapSource_mem_nhds_positiveCausticPointX
    {κ α : ℝ}
    (hκ : 0 < κ)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18) :
    outsideCoreOverlapSource κ α ∈ 𝓝 (positiveCausticPointX κ) := by
  have hαπ : α < Real.pi := by
    exact hα.trans (lt_trans (by norm_num) Real.pi_gt_three)
  have hxOutside : positiveCausticPointX κ ∈ (radialCore κ α)ᶜ :=
    positiveCausticPointX_not_mem_radialCore hκ hαπ
  have houtside : (radialCore κ α)ᶜ ∈ 𝓝 (positiveCausticPointX κ) :=
    (isClosed_radialCore κ α).isOpen_compl.mem_nhds hxOutside
  have hcollapse :
      straightInterpolation κ (1 / 2 : ℝ) (positiveCausticPointX κ) = (0, 0) :=
    (positive_caustic_circle_outside_core_maps_origin hκ hαπ
      (positiveCausticPointX_radiusSquared hκ)).2
  have himage := radialCoreImage_mem_nhds_origin hκ hκsmall hα
  rw [← hcollapse] at himage
  have hpreimage :
      straightInterpolation κ (1 / 2 : ℝ) ⁻¹'
          radialCoreImage κ α (1 / 2 : ℝ) ∈
        𝓝 (positiveCausticPointX κ) :=
    (continuous_straightInterpolation κ (1 / 2 : ℝ)).continuousAt himage
  exact inter_mem houtside hpreimage

theorem standardGaussianDensity_ne_zero (z : ℝ × ℝ) :
    standardGaussianDensity z ≠ 0 := by
  apply ne_of_gt
  unfold standardGaussianDensity
  rw [ENNReal.ofReal_pos]
  positivity

/-- Every nonempty open subset of the plane has positive mass under the exact
standard Gaussian measure used by the radial-twist development. -/
theorem standardGaussianMeasure_pos_of_isOpen
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < standardGaussianMeasure U := by
  rw [pos_iff_ne_zero]
  intro hzero
  have hvanish :
      volume ({z | standardGaussianDensity z ≠ 0} ∩ U) = 0 :=
    (withDensity_apply_eq_zero standardGaussianDensity_measurable).mp
      (by simpa [standardGaussianMeasure] using hzero)
  have hset : {z | standardGaussianDensity z ≠ 0} ∩ U = U := by
    ext z
    simp [standardGaussianDensity_ne_zero]
  rw [hset] at hvanish
  exact hU.measure_ne_zero volume hne hvanish

/-- The outside source mapping into the exact core image has strictly positive
Gaussian mass.  Hence the full posterior cannot discard it as a null caustic
artifact. -/
theorem standardGaussianMeasure_outsideCoreOverlapSource_pos
    {κ α : ℝ}
    (hκ : 0 < κ)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18) :
    0 < standardGaussianMeasure (outsideCoreOverlapSource κ α) := by
  have hnhds := outsideCoreOverlapSource_mem_nhds_positiveCausticPointX
    hκ hκsmall hα
  rcases mem_nhds_iff.mp hnhds with ⟨U, hUS, hUopen, hxU⟩
  exact (standardGaussianMeasure_pos_of_isOpen hUopen ⟨_, hxU⟩).trans_le
    (measure_mono hUS)

/-- Exact measure decomposition into the injective-core contribution and the
outside contribution.  The second summand is not an optional error term. -/
theorem midpointGaussianPushforward_eq_core_add_outside
    (κ α : ℝ) :
    Measure.map (straightInterpolation κ (1 / 2 : ℝ)) standardGaussianMeasure =
      Measure.map (straightInterpolation κ (1 / 2 : ℝ))
          (standardGaussianMeasure.restrict (radialCore κ α)) +
        Measure.map (straightInterpolation κ (1 / 2 : ℝ))
          (standardGaussianMeasure.restrict (radialCore κ α)ᶜ) := by
  rw [← Measure.map_add _ _ (continuous_straightInterpolation κ (1 / 2 : ℝ)).measurable,
    Measure.restrict_add_restrict_compl (measurableSet_radialCore κ α)]

/-- The outside pushforward assigns positive mass to the exact core image, so
the image-side density may contain multiple branch contributions on a set of
positive measure. -/
theorem outside_pushforward_coreImage_pos
    {κ α : ℝ}
    (hκ : 0 < κ)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18) :
    0 < (Measure.map (straightInterpolation κ (1 / 2 : ℝ))
      (standardGaussianMeasure.restrict (radialCore κ α)ᶜ))
        (radialCoreImage κ α (1 / 2 : ℝ)) := by
  rw [Measure.map_apply (continuous_straightInterpolation κ (1 / 2 : ℝ)).measurable
    (measurableSet_radialCoreImage (ne_of_gt hκ) hκsmall hα (by norm_num) (by norm_num))]
  rw [Measure.restrict_apply
    ((continuous_straightInterpolation κ (1 / 2 : ℝ)).measurable
      (measurableSet_radialCoreImage (ne_of_gt hκ) hκsmall hα
        (by norm_num) (by norm_num)))]
  simpa [outsideCoreOverlapSource, inter_comm] using
    standardGaussianMeasure_outsideCoreOverlapSource_pos hκ hκsmall hα

end

end VPSP.RadialTwistCoreOverlap

#print axioms VPSP.RadialTwistCoreOverlap.exists_outside_core_preimage_in_exact_core_image
#print axioms VPSP.RadialTwistCoreOverlap.exists_distinct_core_and_outside_preimages
#print axioms VPSP.RadialTwistCoreOverlap.straightInterpolationDerivative_det_zero_on_positive_caustic
#print axioms VPSP.RadialTwistCoreOverlap.radialCoreImage_mem_nhds_origin
#print axioms VPSP.RadialTwistCoreOverlap.standardGaussianMeasure_outsideCoreOverlapSource_pos
#print axioms VPSP.RadialTwistCoreOverlap.midpointGaussianPushforward_eq_core_add_outside
#print axioms VPSP.RadialTwistCoreOverlap.outside_pushforward_coreImage_pos
