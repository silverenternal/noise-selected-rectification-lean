import Research.NoiseSelectedRectification.P1RankSelectedProductChartRegularity

/-!
# Recognition of a clean fibre from a tangent-normalized parametrization

The rank-selected implicit chart concerns the derivative-range projection of a
residual. At a rank-deficient point this projected fibre can be larger than
the original fibre. This module proves a sharper local bridge: one C¹
parametrization of the actual fibre, tangent-normalized at the selected point,
forces local projected/original fibre equality. The orthogonal kernel
coordinate of the parametrization has identity derivative, so strict IFT
makes it locally onto the tangential coordinates of the projected IFT chart.
Chart injectivity then identifies every nearby projected-fibre point with a
point on the real fibre.

This does not claim that an arbitrary clean embedded fibre already supplies
the parametrization. It removes the former separate projected-fibre image
equality assumption once a natural tangent-normalized clean chart is given.
-/

namespace VPSP.P1KernelTangentFibreRecognition

open Filter Set Topology
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1ProjectedFibreCompatibility
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1CleanFullFibreParametrization
open VPSP.P1RankSelectedProductCoV
open VPSP.P1RankSelectedProductChartRegularity

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Tangential parameter type of the literal rank-selected product chart. -/
abbrev RankSelectedTangent (f : E → F) (x : E) : Type _ :=
  (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker

/-- A real-fibre chart expressed in precisely the kernel coordinates used by
the rank-selected IFT chart. -/
structure KernelTangentOriginalFibreParametrization
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) where
  parametrization : RankSelectedTangent f x → E
  parameter_domain : Set (RankSelectedTangent f x)
  isOpen_parameter_domain : IsOpen parameter_domain
  zero_mem_parameter_domain : 0 ∈ parameter_domain
  value_zero : parametrization 0 = x
  maps_to_originalFibre : ∀ t ∈ parameter_domain, parametrization t ∈ originalFibre f x
  hasStrictFDerivAt : HasStrictFDerivAt parametrization
    (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker.subtypeL 0

namespace KernelTangentOriginalFibreParametrization

/-- Tangential coordinate induced by the real-fibre parametrization. -/
def tangentTransition
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : KernelTangentOriginalFibreParametrization f hf x) :
    RankSelectedTangent f x → RankSelectedTangent f x :=
  fun t => orthogonalKernelCoordinate
    (fderiv ℝ (derivativeRangeResidual f x) x) (data.parametrization t - x)

/-- Tangent normalization makes the transition derivative literally the
identity; it is not a separately assumed chart-transition derivative. -/
theorem hasStrictFDerivAt_tangentTransition
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : KernelTangentOriginalFibreParametrization f hf x) :
    HasStrictFDerivAt (tangentTransition f hf x data)
      (ContinuousLinearEquiv.refl ℝ (RankSelectedTangent f x)).toContinuousLinearMap 0 := by
  have hraw : HasStrictFDerivAt (fun t : RankSelectedTangent f x =>
      orthogonalKernelCoordinate
        (fderiv ℝ (derivativeRangeResidual f x) x) (data.parametrization t - x))
      (orthogonalKernelCoordinate
        (fderiv ℝ (derivativeRangeResidual f x) x) ∘L
          (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker.subtypeL) 0 := by
    exact (orthogonalKernelCoordinate
      (fderiv ℝ (derivativeRangeResidual f x) x)).hasStrictFDerivAt.comp 0
        (data.hasStrictFDerivAt.sub_const x)
  have hlinear :
      orthogonalKernelCoordinate
        (fderiv ℝ (derivativeRangeResidual f x) x) ∘L
          (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker.subtypeL =
        (ContinuousLinearEquiv.refl ℝ (RankSelectedTangent f x)).toContinuousLinearMap := by
    ext t
    simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL]
    exact congrArg Subtype.val
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self t)
  rw [hlinear] at hraw
  exact hraw

/-- The strict-IFT local chart for the tangential transition. -/
noncomputable def tangentTransitionChart
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : KernelTangentOriginalFibreParametrization f hf x) :
    OpenPartialHomeomorph (RankSelectedTangent f x) (RankSelectedTangent f x) :=
  (hasStrictFDerivAt_tangentTransition f hf x data).toOpenPartialHomeomorph
    (tangentTransition f hf x data)

/-- The domain and real chart-source conditions form a true neighbourhood of
the tangent origin using only strict differentiability at that origin. -/
theorem parameterAndChartSource_mem_nhds
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : KernelTangentOriginalFibreParametrization f hf x) :
    data.parameter_domain ∩
      data.parametrization ⁻¹' (rankSelectedOrthogonalProductChart f hf x).source ∈ 𝓝 0 := by
  have hparameter : data.parameter_domain ∈ 𝓝 (0 : RankSelectedTangent f x) :=
    data.isOpen_parameter_domain.mem_nhds data.zero_mem_parameter_domain
  have hchart_at_param : (rankSelectedOrthogonalProductChart f hf x).source ∈
      𝓝 (data.parametrization 0) := by
    rw [data.value_zero]
    exact (rankSelectedOrthogonalProductChart f hf x).open_source.mem_nhds
      (mem_rankSelectedOrthogonalProductChart_source f hf x)
  have hpreimage : data.parametrization ⁻¹'
      (rankSelectedOrthogonalProductChart f hf x).source ∈ 𝓝 (0 : RankSelectedTangent f x) :=
    data.hasStrictFDerivAt.continuousAt hchart_at_param
  exact inter_mem hparameter hpreimage

/-- A positive radius entirely inside the local real-fibre parameter domain
and the genuine rank-selected chart source. -/
noncomputable def tangentTransitionSupportRadius
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : KernelTangentOriginalFibreParametrization f hf x) : ℝ :=
  Classical.choose (Metric.mem_nhds_iff.mp (parameterAndChartSource_mem_nhds f hf x data))

theorem tangentTransitionSupportRadius_pos
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : KernelTangentOriginalFibreParametrization f hf x) :
    0 < tangentTransitionSupportRadius f hf x data :=
  (Classical.choose_spec
    (Metric.mem_nhds_iff.mp (parameterAndChartSource_mem_nhds f hf x data))).1

theorem ball_tangentTransitionSupportRadius_subset
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : KernelTangentOriginalFibreParametrization f hf x) :
    Metric.ball 0 (tangentTransitionSupportRadius f hf x data) ⊆
      data.parameter_domain ∩
        data.parametrization ⁻¹' (rankSelectedOrthogonalProductChart f hf x).source :=
  (Classical.choose_spec
    (Metric.mem_nhds_iff.mp (parameterAndChartSource_mem_nhds f hf x data))).2

/-- A deliberately chosen open ball on which all local hypotheses needed by
the two IFT charts hold. -/
def tangentTransitionSupport
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : KernelTangentOriginalFibreParametrization f hf x) :
    Set (RankSelectedTangent f x) :=
  Metric.ball 0 (tangentTransitionSupportRadius f hf x data)

theorem isOpen_tangentTransitionSupport
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : KernelTangentOriginalFibreParametrization f hf x) :
    IsOpen (tangentTransitionSupport f hf x data) :=
  Metric.isOpen_ball

theorem zero_mem_tangentTransitionSupport
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : KernelTangentOriginalFibreParametrization f hf x) :
    0 ∈ tangentTransitionSupport f hf x data := by
  change dist (0 : RankSelectedTangent f x) 0 < tangentTransitionSupportRadius f hf x data
  simpa using tangentTransitionSupportRadius_pos f hf x data

/-- Restriction of the tangential IFT chart to parameters for which its
ambient real-fibre parametrization is in the actual chart source. -/
noncomputable def restrictedTangentTransitionChart
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : KernelTangentOriginalFibreParametrization f hf x) :
    OpenPartialHomeomorph (RankSelectedTangent f x) (RankSelectedTangent f x) :=
  (tangentTransitionChart f hf x data).restrOpen
    (tangentTransitionSupport f hf x data)
    (isOpen_tangentTransitionSupport f hf x data)

theorem zero_mem_tangentTransitionChart_source
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : KernelTangentOriginalFibreParametrization f hf x) :
    0 ∈ (restrictedTangentTransitionChart f hf x data).source := by
  change 0 ∈ ((tangentTransitionChart f hf x data).restrOpen
    (tangentTransitionSupport f hf x data)
    (isOpen_tangentTransitionSupport f hf x data)).source
  rw [OpenPartialHomeomorph.restrOpen_source]
  exact ⟨(hasStrictFDerivAt_tangentTransition f hf x data).mem_toOpenPartialHomeomorph_source,
    zero_mem_tangentTransitionSupport f hf x data⟩

/-- The transition fixes the tangent origin because the real chart is based
at the selected ambient point. -/
theorem tangentTransition_zero
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : KernelTangentOriginalFibreParametrization f hf x) :
    tangentTransition f hf x data 0 = 0 := by
  change (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker.orthogonalProjectionOnto
      (data.parametrization 0 - x) = 0
  rw [data.value_zero, sub_self]
  exact (orthogonalKernelCoordinate
    (fderiv ℝ (derivativeRangeResidual f x) x)).map_zero

/-- The real chart has the same rank-selected coordinates on its local
parameter domain. -/
theorem rankSelectedChart_apply_parametrization
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : KernelTangentOriginalFibreParametrization f hf x)
    (t : RankSelectedTangent f x) (ht : t ∈ data.parameter_domain) :
    rankSelectedOrthogonalProductChart f hf x (data.parametrization t) =
      (derivativeRangeProjection (fderiv ℝ f x) (f x),
        tangentTransition f hf x data t) := by
  apply Prod.ext
  · rw [rankSelectedOrthogonalProductChart_fst]
    have htfibre := data.maps_to_originalFibre t ht
    change f (data.parametrization t) = f x at htfibre
    rw [htfibre]
  · rw [rankSelectedOrthogonalProductChart_snd]
    rfl

/-- An open ambient neighbourhood: real chart source intersected with the
preimage of the open tangential IFT target. -/
noncomputable def recognitionDomain
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : KernelTangentOriginalFibreParametrization f hf x) : Set E :=
  let chart := rankSelectedOrthogonalProductChart f hf x
  let transition := restrictedTangentTransitionChart f hf x data
  chart.source ∩ chart ⁻¹' (Set.univ ×ˢ transition.target)

theorem recognitionDomain_mem_nhds
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : KernelTangentOriginalFibreParametrization f hf x) :
    recognitionDomain f hf x data ∈ 𝓝 x := by
  let chart := rankSelectedOrthogonalProductChart f hf x
  let transition := restrictedTangentTransitionChart f hf x data
  have hx_source : x ∈ chart.source := mem_rankSelectedOrthogonalProductChart_source f hf x
  have hzero_source : (0 : RankSelectedTangent f x) ∈ transition.source :=
    zero_mem_tangentTransitionChart_source f hf x data
  have hzero_target : (0 : RankSelectedTangent f x) ∈ transition.target := by
    have hmap := transition.map_source hzero_source
    change tangentTransition f hf x data 0 ∈ transition.target at hmap
    rw [tangentTransition_zero f hf x data] at hmap
    exact hmap
  have hchart_x : chart x =
      (derivativeRangeProjection (fderiv ℝ f x) (f x), (0 : RankSelectedTangent f x)) := by
    apply Prod.ext
    · rw [rankSelectedOrthogonalProductChart_fst]
    · rw [rankSelectedOrthogonalProductChart_snd]
      change (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker.orthogonalProjectionOnto
        (x - x) = 0
      rw [sub_self]
      exact (orthogonalKernelCoordinate
        (fderiv ℝ (derivativeRangeResidual f x) x)).map_zero
  have hproduct : Set.univ ×ˢ transition.target ∈ 𝓝 (chart x) := by
    rw [hchart_x]
    exact (isOpen_univ.prod transition.open_target).mem_nhds ⟨mem_univ _, hzero_target⟩
  have hpreimage : chart ⁻¹' (Set.univ ×ˢ transition.target) ∈ 𝓝 x :=
    chart.continuousAt hx_source hproduct
  simpa only [recognitionDomain, chart, transition] using
    inter_mem (chart.open_source.mem_nhds hx_source) hpreimage

/-- A nearby projected-fibre point has a tangential coordinate in the strict
IFT target. The transition provides a real-fibre parameter with that
coordinate, and injectivity of the actual rank-selected chart identifies the
two points. -/
theorem projectedFibreCompatibilityOn_of_kernelTangentParametrization
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : KernelTangentOriginalFibreParametrization f hf x) :
    ProjectedFibreCompatibilityOn f x (recognitionDomain f hf x data) := by
  intro z hz hz_projected
  let chart := rankSelectedOrthogonalProductChart f hf x
  let transition := restrictedTangentTransitionChart f hf x data
  have hz_source : z ∈ chart.source := hz.1
  have hz_target : chart z ∈ Set.univ ×ˢ transition.target := hz.2
  have hz_fst : (chart z).fst = derivativeRangeProjection (fderiv ℝ f x) (f x) := by
    rw [rankSelectedOrthogonalProductChart_fst]
    exact hz_projected
  have hz_snd : (chart z).snd ∈ transition.target := hz_target.2
  rw [← transition.image_source_eq_target] at hz_snd
  rcases hz_snd with ⟨t, ht_source, ht_value⟩
  change tangentTransition f hf x data t = (chart z).snd at ht_value
  have hpt_target : (derivativeRangeProjection (fderiv ℝ f x) (f x),
      tangentTransition f hf x data t) ∈ chart.target := by
    have hpair :
        (derivativeRangeProjection (fderiv ℝ f x) (f x), tangentTransition f hf x data t) =
          chart z := by
      exact Prod.ext hz_fst.symm ht_value
    rw [hpair]
    exact chart.map_source hz_source
  have hpt_source : data.parametrization t ∈ chart.source := by
    have ht_base : t ∈ (tangentTransitionChart f hf x data).source ∩
        tangentTransitionSupport f hf x data := by
      simpa only [restrictedTangentTransitionChart,
        OpenPartialHomeomorph.restrOpen_source, transition] using ht_source
    exact (ball_tangentTransitionSupportRadius_subset f hf x data ht_base.2).2
  have ht_domain : t ∈ data.parameter_domain := by
    have ht_base : t ∈ (tangentTransitionChart f hf x data).source ∩
        tangentTransitionSupport f hf x data := by
      simpa only [restrictedTangentTransitionChart,
        OpenPartialHomeomorph.restrOpen_source, transition] using ht_source
    exact (ball_tangentTransitionSupportRadius_subset f hf x data ht_base.2).1
  have hchart_equal : chart z = chart (data.parametrization t) := by
    rw [rankSelectedChart_apply_parametrization f hf x data t ht_domain]
    apply Prod.ext
    · exact hz_fst
    · exact ht_value.symm
  have hzeq : z = data.parametrization t :=
    chart.injOn hz_source hpt_source hchart_equal
  rw [hzeq]
  exact data.maps_to_originalFibre t ht_domain

theorem hasLocalProjectedFibreCompatibility_of_kernelTangentParametrization
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : KernelTangentOriginalFibreParametrization f hf x) :
    HasLocalProjectedFibreCompatibility f x :=
  ⟨recognitionDomain f hf x data, recognitionDomain_mem_nhds f hf x data,
    projectedFibreCompatibilityOn_of_kernelTangentParametrization f hf x data⟩

/-- The derived local compatibility can be exported to the existing full
fibre/COV interface without adding any new geometric hypothesis.  The
identity parametrization is deliberate: by this point the equality of the
two real local fibre sets has been *proved*, so no second chart construction
is needed merely to reuse the downstream square-COV theorem. -/
noncomputable def localCleanFullFibreData_of_kernelTangentParametrization
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : KernelTangentOriginalFibreParametrization f hf x) :
    LocalCleanFullFibreData f x where
  parameter := E
  parameter_source := recognitionDomain f hf x data ∩ originalFibre f x
  parametrization := id
  domain := recognitionDomain f hf x data
  domain_mem_nhds := recognitionDomain_mem_nhds f hf x data
  inter_originalFibre_eq_image := by
    exact (Set.image_id (recognitionDomain f hf x data ∩ originalFibre f x)).symm
  inter_projectedFibre_eq_image := by
    rw [← inter_originalFibre_eq_inter_projectedFibre_of_compatibility f x
      (recognitionDomain f hf x data)
      (projectedFibreCompatibilityOn_of_kernelTangentParametrization f hf x data)]
    exact (Set.image_id (recognitionDomain f hf x data ∩ originalFibre f x)).symm

/-- End-to-end local COV cell from the natural clean-fibre parametrization.
It has a positive real radius, belongs to the genuine rank-selected chart
source, retains a positive lower bound on the canonical square Jacobian, and
uses the original rather than projected fibre for its zero slice. -/
theorem exists_pos_radius_originalFibreC1COVCell_of_kernelTangentParametrization
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : KernelTangentOriginalFibreParametrization f hf x)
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
            ({derivativeRangeProjection (fderiv ℝ f x) (f x)} ×ˢ Set.univ)) :=
  exists_pos_radius_originalFibreC1COVCell f hf x
    (localCleanFullFibreData_of_kernelTangentParametrization f hf x data)
    target_to_ambient

/-- A local real-fibre chart need not be written in the kernel subtype from
the outset.  This record is the coordinate-free interface supplied by an
embedded-submanifold chart: it carries an abstract local parameter space and
the one linear identification of its tangent coordinates with the selected
kernel.  The derivative condition is stated before reparametrization, so the
kernel-coordinate chart below is a theorem rather than an extra premise. -/
structure AbstractTangentOriginalFibreParametrization
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) (P : Type*)
    [NormedAddCommGroup P] [NormedSpace ℝ P] where
  parametrization : P → E
  parameter_domain : Set P
  isOpen_parameter_domain : IsOpen parameter_domain
  zero_mem_parameter_domain : 0 ∈ parameter_domain
  value_zero : parametrization 0 = x
  maps_to_originalFibre : ∀ p ∈ parameter_domain, parametrization p ∈ originalFibre f x
  tangent_coordinate_equiv : P ≃L[ℝ] RankSelectedTangent f x
  hasStrictFDerivAt : HasStrictFDerivAt parametrization
    ((fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker.subtypeL ∘L
      tangent_coordinate_equiv.toContinuousLinearMap) 0

namespace AbstractTangentOriginalFibreParametrization

/-- Transport an abstract clean-fibre chart into the literal kernel
coordinates of the rank-selected IFT chart.  Openness is transported by the
continuous linear equivalence, and the chain rule cancels the two tangent
coordinate maps in the derivative. -/
noncomputable def toKernelTangent
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) (P : Type*)
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (data : AbstractTangentOriginalFibreParametrization f hf x P) :
    KernelTangentOriginalFibreParametrization f hf x where
  parametrization := fun t => data.parametrization (data.tangent_coordinate_equiv.symm t)
  parameter_domain := data.tangent_coordinate_equiv '' data.parameter_domain
  isOpen_parameter_domain :=
    data.tangent_coordinate_equiv.isOpenMap data.parameter_domain data.isOpen_parameter_domain
  zero_mem_parameter_domain := by
    refine ⟨0, data.zero_mem_parameter_domain, ?_⟩
    simp
  value_zero := by
    simpa using data.value_zero
  maps_to_originalFibre := by
    rintro _ ⟨p, hp, rfl⟩
    simpa using data.maps_to_originalFibre p hp
  hasStrictFDerivAt := by
    have houter : HasStrictFDerivAt data.parametrization
        ((fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker.subtypeL ∘L
          data.tangent_coordinate_equiv.toContinuousLinearMap)
        (data.tangent_coordinate_equiv.symm 0) := by
      simpa using data.hasStrictFDerivAt
    have hcomp := houter.comp 0
      data.tangent_coordinate_equiv.symm.toContinuousLinearMap.hasStrictFDerivAt
    have hlinear :
        (((fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker.subtypeL ∘L
          data.tangent_coordinate_equiv.toContinuousLinearMap) ∘L
          data.tangent_coordinate_equiv.symm.toContinuousLinearMap) =
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker.subtypeL := by
      ext t
      simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL]
      simp
    simpa only [ContinuousLinearMap.comp_assoc, hlinear] using hcomp

/-- Coordinate-free embedded-chart data therefore discharges the same local
projected/original-fibre compatibility interface. -/
theorem hasLocalProjectedFibreCompatibility_of_abstractTangentParametrization
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) (P : Type*)
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (data : AbstractTangentOriginalFibreParametrization f hf x P) :
    HasLocalProjectedFibreCompatibility f x :=
  hasLocalProjectedFibreCompatibility_of_kernelTangentParametrization f hf x
    (toKernelTangent f hf x P data)

/-- The coordinate-free chart also reaches the genuine original-fibre
positive-radius COV cell through the derived kernel-coordinate chart. -/
theorem exists_pos_radius_originalFibreC1COVCell_of_abstractTangentParametrization
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) (P : Type*)
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (data : AbstractTangentOriginalFibreParametrization f hf x P)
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
            ({derivativeRangeProjection (fderiv ℝ f x) (f x)} ×ˢ Set.univ)) :=
  exists_pos_radius_originalFibreC1COVCell_of_kernelTangentParametrization f hf x
    (toKernelTangent f hf x P data) target_to_ambient

/-- Turn the differential statement delivered by a standard embedded-chart
construction into the required tangent-coordinate equivalence.  The map is
the derivative corestricted to the selected kernel; injectivity and exact
range equality are both explicit, so no dimension-counting or arbitrary
basis choice is hidden here. -/
noncomputable def tangentCoordinateEquivOfInjectiveRange
    (f : E → F) (x : E) (P : Type*)
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (derivative : P →L[ℝ] E)
    (hinjective : Function.Injective derivative)
    (hrange : derivative.toLinearMap.range =
      (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :
    P ≃L[ℝ] RankSelectedTangent f x := by
  let restricted : P →L[ℝ] RankSelectedTangent f x :=
    derivative.codRestrict (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker
      (fun p => by
        rw [← hrange]
        exact LinearMap.mem_range_self derivative.toLinearMap p)
  apply ContinuousLinearEquiv.ofBijective restricted
  · rw [ContinuousLinearMap.ker_codRestrict]
    exact LinearMap.ker_eq_bot.mpr hinjective
  · apply LinearMap.range_eq_top.mpr
    intro t
    have ht : (t : E) ∈ derivative.toLinearMap.range := by
      rw [hrange]
      exact t.property
    rcases ht with ⟨p, hp⟩
    refine ⟨p, ?_⟩
    apply Subtype.ext
    exact hp

/-- Standard local clean-chart data at the exact differential granularity
used by the constant-rank theorem.  Unlike `AbstractTangent...`, this record
does not assume a tangent-coordinate equivalence: the next definition proves
it from the derivative's injectivity and its literal kernel range. -/
structure StrictOriginalFibreChartAt
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) (P : Type*)
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] where
  parametrization : P → E
  parameter_domain : Set P
  isOpen_parameter_domain : IsOpen parameter_domain
  zero_mem_parameter_domain : 0 ∈ parameter_domain
  value_zero : parametrization 0 = x
  maps_to_originalFibre : ∀ p ∈ parameter_domain, parametrization p ∈ originalFibre f x
  derivative : P →L[ℝ] E
  hasStrictFDerivAt : HasStrictFDerivAt parametrization derivative 0
  derivative_injective : Function.Injective derivative
  derivative_range_eq_tangent : derivative.toLinearMap.range =
    (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker

namespace StrictOriginalFibreChartAt

/-- The standard derivative-image formulation transports canonically to the
abstract tangent-coordinate interface. -/
noncomputable def toAbstractTangent
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) (P : Type*)
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (data : StrictOriginalFibreChartAt f hf x P) :
    AbstractTangentOriginalFibreParametrization f hf x P where
  parametrization := data.parametrization
  parameter_domain := data.parameter_domain
  isOpen_parameter_domain := data.isOpen_parameter_domain
  zero_mem_parameter_domain := data.zero_mem_parameter_domain
  value_zero := data.value_zero
  maps_to_originalFibre := data.maps_to_originalFibre
  tangent_coordinate_equiv := tangentCoordinateEquivOfInjectiveRange f x P
    data.derivative data.derivative_injective data.derivative_range_eq_tangent
  hasStrictFDerivAt := by
    convert data.hasStrictFDerivAt using 1
    ext p
    rfl

/-- A genuine local embedded-fibre chart whose derivative has image equal to
the tangent kernel now reaches local original/projected-fibre recognition;
no preliminary coordinate normalization is required of the caller. -/
theorem hasLocalProjectedFibreCompatibility_of_strictOriginalFibreChart
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) (P : Type*)
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (data : StrictOriginalFibreChartAt f hf x P) :
    HasLocalProjectedFibreCompatibility f x :=
  hasLocalProjectedFibreCompatibility_of_abstractTangentParametrization f hf x P
    (toAbstractTangent f hf x P data)

/-- The same standard chart data reaches the original-fibre COV cell with a
positive radius and canonical square-Jacobian lower bound. -/
theorem exists_pos_radius_originalFibreC1COVCell_of_strictOriginalFibreChart
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) (P : Type*)
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (data : StrictOriginalFibreChartAt f hf x P)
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
            ({derivativeRangeProjection (fderiv ℝ f x) (f x)} ×ˢ Set.univ)) :=
  exists_pos_radius_originalFibreC1COVCell_of_abstractTangentParametrization f hf x P
    (toAbstractTangent f hf x P data) target_to_ambient

/-- The same local chart interface, but stated in the standard clean-fibre
language: the chart derivative has image exactly `ker DF(x)`.  This avoids
making callers mention the frozen projected residual, whose kernel equality
is proved separately by the rank-selector construction. -/
structure StrictOriginalFibreChartAtOriginalKernel
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) (P : Type*)
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] where
  parametrization : P → E
  parameter_domain : Set P
  isOpen_parameter_domain : IsOpen parameter_domain
  zero_mem_parameter_domain : 0 ∈ parameter_domain
  value_zero : parametrization 0 = x
  maps_to_originalFibre : ∀ p ∈ parameter_domain, parametrization p ∈ originalFibre f x
  derivative : P →L[ℝ] E
  hasStrictFDerivAt : HasStrictFDerivAt parametrization derivative 0
  derivative_injective : Function.Injective derivative
  derivative_range_eq_original_kernel : derivative.toLinearMap.range =
    (fderiv ℝ f x).toLinearMap.ker

namespace StrictOriginalFibreChartAtOriginalKernel

/-- The rank selector has the same tangent kernel as the original residual,
so a standard clean-fibre chart is immediately a strict chart for the
rank-selected local recognition theorem. -/
noncomputable def toStrictOriginalFibreChart
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) (P : Type*)
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (data : StrictOriginalFibreChartAtOriginalKernel f hf x P) :
    StrictOriginalFibreChartAt f hf x P where
  parametrization := data.parametrization
  parameter_domain := data.parameter_domain
  isOpen_parameter_domain := data.isOpen_parameter_domain
  zero_mem_parameter_domain := data.zero_mem_parameter_domain
  value_zero := data.value_zero
  maps_to_originalFibre := data.maps_to_originalFibre
  derivative := data.derivative
  hasStrictFDerivAt := data.hasStrictFDerivAt
  derivative_injective := data.derivative_injective
  derivative_range_eq_tangent := by
    calc
      data.derivative.toLinearMap.range = (fderiv ℝ f x).toLinearMap.ker :=
        data.derivative_range_eq_original_kernel
      _ = (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker :=
        (ker_fderiv_derivativeRangeResidual_eq f hf x).symm

/-- Standard clean-chart tangent data yields local projected/original-fibre
compatibility without a separate range-projection compatibility premise. -/
theorem hasLocalProjectedFibreCompatibility_of_originalKernelChart
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) (P : Type*)
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (data : StrictOriginalFibreChartAtOriginalKernel f hf x P) :
    HasLocalProjectedFibreCompatibility f x :=
  hasLocalProjectedFibreCompatibility_of_strictOriginalFibreChart f hf x P
    (toStrictOriginalFibreChart f hf x P data)

/-- The standard original-kernel formulation also reaches the certified local
original-fibre COV cell. -/
theorem exists_pos_radius_originalFibreC1COVCell_of_originalKernelChart
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) (P : Type*)
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (data : StrictOriginalFibreChartAtOriginalKernel f hf x P)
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
            ({derivativeRangeProjection (fderiv ℝ f x) (f x)} ×ˢ Set.univ)) :=
  exists_pos_radius_originalFibreC1COVCell_of_strictOriginalFibreChart f hf x P
    (toStrictOriginalFibreChart f hf x P data) target_to_ambient

end StrictOriginalFibreChartAtOriginalKernel

end StrictOriginalFibreChartAt

end AbstractTangentOriginalFibreParametrization

end KernelTangentOriginalFibreParametrization

end

end VPSP.P1KernelTangentFibreRecognition

#print axioms VPSP.P1KernelTangentFibreRecognition.KernelTangentOriginalFibreParametrization.hasStrictFDerivAt_tangentTransition
#print axioms VPSP.P1KernelTangentFibreRecognition.KernelTangentOriginalFibreParametrization.rankSelectedChart_apply_parametrization
#print axioms VPSP.P1KernelTangentFibreRecognition.KernelTangentOriginalFibreParametrization.recognitionDomain_mem_nhds
#print axioms VPSP.P1KernelTangentFibreRecognition.KernelTangentOriginalFibreParametrization.projectedFibreCompatibilityOn_of_kernelTangentParametrization
#print axioms VPSP.P1KernelTangentFibreRecognition.KernelTangentOriginalFibreParametrization.hasLocalProjectedFibreCompatibility_of_kernelTangentParametrization
#print axioms VPSP.P1KernelTangentFibreRecognition.KernelTangentOriginalFibreParametrization.localCleanFullFibreData_of_kernelTangentParametrization
#print axioms VPSP.P1KernelTangentFibreRecognition.KernelTangentOriginalFibreParametrization.exists_pos_radius_originalFibreC1COVCell_of_kernelTangentParametrization
#print axioms VPSP.P1KernelTangentFibreRecognition.KernelTangentOriginalFibreParametrization.AbstractTangentOriginalFibreParametrization.toKernelTangent
#print axioms VPSP.P1KernelTangentFibreRecognition.KernelTangentOriginalFibreParametrization.AbstractTangentOriginalFibreParametrization.hasLocalProjectedFibreCompatibility_of_abstractTangentParametrization
#print axioms VPSP.P1KernelTangentFibreRecognition.KernelTangentOriginalFibreParametrization.AbstractTangentOriginalFibreParametrization.exists_pos_radius_originalFibreC1COVCell_of_abstractTangentParametrization
#print axioms VPSP.P1KernelTangentFibreRecognition.KernelTangentOriginalFibreParametrization.AbstractTangentOriginalFibreParametrization.tangentCoordinateEquivOfInjectiveRange
#print axioms VPSP.P1KernelTangentFibreRecognition.KernelTangentOriginalFibreParametrization.AbstractTangentOriginalFibreParametrization.StrictOriginalFibreChartAt.toAbstractTangent
#print axioms VPSP.P1KernelTangentFibreRecognition.KernelTangentOriginalFibreParametrization.AbstractTangentOriginalFibreParametrization.StrictOriginalFibreChartAt.hasLocalProjectedFibreCompatibility_of_strictOriginalFibreChart
#print axioms VPSP.P1KernelTangentFibreRecognition.KernelTangentOriginalFibreParametrization.AbstractTangentOriginalFibreParametrization.StrictOriginalFibreChartAt.exists_pos_radius_originalFibreC1COVCell_of_strictOriginalFibreChart
#print axioms VPSP.P1KernelTangentFibreRecognition.KernelTangentOriginalFibreParametrization.AbstractTangentOriginalFibreParametrization.StrictOriginalFibreChartAt.StrictOriginalFibreChartAtOriginalKernel.toStrictOriginalFibreChart
#print axioms VPSP.P1KernelTangentFibreRecognition.KernelTangentOriginalFibreParametrization.AbstractTangentOriginalFibreParametrization.StrictOriginalFibreChartAt.StrictOriginalFibreChartAtOriginalKernel.hasLocalProjectedFibreCompatibility_of_originalKernelChart
#print axioms VPSP.P1KernelTangentFibreRecognition.KernelTangentOriginalFibreParametrization.AbstractTangentOriginalFibreParametrization.StrictOriginalFibreChartAt.StrictOriginalFibreChartAtOriginalKernel.exists_pos_radius_originalFibreC1COVCell_of_originalKernelChart
