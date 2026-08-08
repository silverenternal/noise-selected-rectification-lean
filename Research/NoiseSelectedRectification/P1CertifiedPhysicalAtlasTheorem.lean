import Research.NoiseSelectedRectification.P1StratifiedActualPosteriorLaw

/-!
# Certified physical-atlas P1 theorem

This module is the narrowed theorem class that sits between the explicit
periodic witness and the still-open arbitrary clean-fibre P1 target.

It does not construct a nonlinear clean atlas from an arbitrary map `F`.
Instead, it states the exact theorem that becomes available once the
geometric work has supplied a certified physical atlas: one integrable
`G_q`-type density on literal allocated cells, a literal low-energy cover,
a normalized finite-noise posterior kernel, a measurable tube-or-cemetery
transport, allocation trace reassembly, local chart limits, and actual
denominator calibration.

The point of this layer is proof hygiene.  The caller cannot provide a
separate `Summable` envelope, a proxy complement mass, or a postulated law
identity.  Those are derived by the imported physical-allocation and
single-integral bridge modules.
-/

namespace VPSP.P1CertifiedPhysicalAtlasTheorem

open Filter MeasureTheory Topology
open scoped BigOperators

open VPSP.P1AllocationTracePartition
open VPSP.P1ActualEnergyAtlasReassembly
open VPSP.P1SingleIntegralEnergyAtlasBridge
open VPSP.P1SingleIntegralEnergyAtlasBridge.SingleIntegralEnergyAtlasCertificate
open VPSP.P1StratifiedActualPosteriorLaw
open VPSP.P1StratifiedTaggedPosteriorLaw

noncomputable section

/-- The canonical epsilon-independent physical allocation carried by a
`SingleIntegralEnergyAtlasCertificate`.  The cells are the certificate's
least-index allocated atlas cells, and the cemetery is the literal complement
of their union.  This removes a duplicate physical-allocation input whenever
the atlas does not itself move with epsilon. -/
def staticAtlasPhysicalTubeAllocation
    {Source Target : Type*} [MeasurableSpace Source]
    [NormedAddCommGroup Target] [MeasurableSpace Target]
    {baseMeasure : Measure Source}
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) baseMeasure) :
    PhysicalTubeAllocation Source where
  cell := fun _epsilon i => certificate.allocatedCell i
  cell_measurable := fun _epsilon i => certificate.allocatedCell_measurable i
  cell_pairwise_disjoint := fun _epsilon => certificate.allocatedCell_pairwise_disjoint
  cemetery := fun _epsilon => atlasOutside certificate.atlas
  cemetery_eq_compl_iUnion := by
    intro _epsilon
    unfold atlasOutside
    rw [← iUnion_allocatedAtlasCell_eq_atlasUnion certificate.atlas]
    rfl

theorem staticAtlasPhysicalTubeAllocation_cell
    {Source Target : Type*} [MeasurableSpace Source]
    [NormedAddCommGroup Target] [MeasurableSpace Target]
    {baseMeasure : Measure Source}
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) baseMeasure)
    (epsilon : ℝ) (i : ℕ) :
    (staticAtlasPhysicalTubeAllocation certificate).cell epsilon i =
      certificate.allocatedCell i := rfl

theorem staticAtlasPhysicalTubeAllocation_cemetery
    {Source Target : Type*} [MeasurableSpace Source]
    [NormedAddCommGroup Target] [MeasurableSpace Target]
    {baseMeasure : Measure Source}
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) baseMeasure)
    (epsilon : ℝ) :
    (staticAtlasPhysicalTubeAllocation certificate).cemetery epsilon =
      atlasOutside certificate.atlas := rfl

/-- The constant-one observable is an admissible bounded-Lipschitz test.
This is the test that turns the full numerator into the real evidence. -/
theorem constantOne_isUnitBoundedLipschitz
    {X : Type*} [PseudoMetricSpace X] :
    IsUnitBoundedLipschitz (fun _x : X => (1 : ℝ)) := by
  constructor
  · intro _x
    norm_num
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simp

/-- For the constant-one observable, the full transported numerator is the
kernel evidence itself.  This is an exact identity before any asymptotics are
taken. -/
theorem fullTubeNumerator_const_one_eq_evidence
    {Source X : Type*} [MeasurableSpace Source] [MeasurableSpace X]
    {baseMeasure : Measure Source}
    (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X) (epsilon : ℝ) :
    fullTubeNumerator kernel transport (fun _x : X => (1 : ℝ)) epsilon =
      kernel.evidence epsilon := by
  unfold fullTubeNumerator
  rw [kernel.evidence_eq_integral]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  ring

/-- Static-atlas denominator calibration derived from the same chart
reassembly used for bounded-Lipschitz tests, applied to the constant-one
observable.  The denominator is therefore not a separate analytic black box
once the constant-observable local limits and cemetery decay have been
proved. -/
theorem certifiedStaticAtlas_denominator_tendsto_of_constant_reassembly
    {Source Target Base X : Type*} [MeasurableSpace Source]
    [NormedAddCommGroup Target] [MeasurableSpace Target] [MeasurableSpace Base]
    {baseMeasure : Measure Source}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) baseMeasure)
    (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X) (htransport : ∀ epsilon, Measurable (transport epsilon))
    (baseMeasureForTrace : Measure Base) (partition : BaseTracePartition baseMeasureForTrace)
    (chartNumeratorLimit : (X → ℝ) → ℕ → ℝ)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    (hlocalLimit : ∀ i,
      Tendsto (fun epsilon : ℝ =>
        allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i)
        (𝓝[>] (0 : ℝ)) (𝓝 (chartNumeratorLimit (fun _x : X => (1 : ℝ)) i)))
    (hchartDom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
        ‖allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i‖ ≤
          certificate.allocatedGeometricMass i)
    (hcemetery :
      Tendsto (fun epsilon : ℝ =>
        cemeteryTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hbaseIntegrable :
      Integrable (baseCoefficient (fun _x : X => (1 : ℝ))) baseMeasureForTrace)
    (hchartLimit : ∀ i,
      chartNumeratorLimit (fun _x : X => (1 : ℝ)) i =
        ∫ s, partition.trace i s *
          baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace) :
    Tendsto kernel.evidence (𝓝[>] (0 : ℝ))
      (𝓝 (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)) := by
  have htest : IsUnitBoundedLipschitz (fun _x : X => (1 : ℝ)) :=
    constantOne_isUnitBoundedLipschitz
  have hnum := VPSP.P1ActualPosteriorAssembly.actualCountableNumerator_tendsto
    (fun epsilon => fullTubeNumerator kernel transport (fun _x : X => (1 : ℝ)) epsilon)
    (fun epsilon => cemeteryTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
      kernel transport (fun _x : X => (1 : ℝ)) epsilon)
    (fun epsilon i => allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
      kernel transport (fun _x : X => (1 : ℝ)) epsilon i)
    (fun i => chartNumeratorLimit (fun _x : X => (1 : ℝ)) i)
    certificate.allocatedGeometricMass
    certificate.allocatedGeometricMass_summable
    hlocalLimit hchartDom hcemetery
    (Filter.Eventually.of_forall fun epsilon =>
      fullTubeNumerator_eq_tsum_allocated_add_cemetery
        (staticAtlasPhysicalTubeAllocation certificate) kernel transport htransport
        (fun _x : X => (1 : ℝ)) htest epsilon)
  have hlimit :
      (∑' i : ℕ, chartNumeratorLimit (fun _x : X => (1 : ℝ)) i) =
        ∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace :=
    tsum_chartNumeratorLimit_eq_baseCoefficient baseMeasureForTrace partition
      baseCoefficient chartNumeratorLimit (fun _x : X => (1 : ℝ))
      hbaseIntegrable hchartLimit
  have hnum' :
      Tendsto
        (fun epsilon : ℝ =>
          fullTubeNumerator kernel transport (fun _x : X => (1 : ℝ)) epsilon)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)) := by
    simpa [hlimit] using hnum
  exact hnum'.congr' (Filter.Eventually.of_forall fun epsilon =>
    fullTubeNumerator_const_one_eq_evidence kernel transport epsilon)

/-- Static-atlas denominator calibration package.  The denominator convergence
is obtained by reassembling the constant-one observable, and nonvanishing is
obtained from strict positivity of the same base coefficient integral. -/
theorem certifiedStaticAtlas_denominator_calibration_package
    {Source Target Base X : Type*} [MeasurableSpace Source]
    [NormedAddCommGroup Target] [MeasurableSpace Target] [MeasurableSpace Base]
    {baseMeasure : Measure Source}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) baseMeasure)
    (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X) (htransport : ∀ epsilon, Measurable (transport epsilon))
    (baseMeasureForTrace : Measure Base) (partition : BaseTracePartition baseMeasureForTrace)
    (chartNumeratorLimit : (X → ℝ) → ℕ → ℝ)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    (hlocalLimit : ∀ i,
      Tendsto (fun epsilon : ℝ =>
        allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i)
        (𝓝[>] (0 : ℝ)) (𝓝 (chartNumeratorLimit (fun _x : X => (1 : ℝ)) i)))
    (hchartDom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
        ‖allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i‖ ≤
          certificate.allocatedGeometricMass i)
    (hcemetery :
      Tendsto (fun epsilon : ℝ =>
        cemeteryTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hbaseIntegrable :
      Integrable (baseCoefficient (fun _x : X => (1 : ℝ))) baseMeasureForTrace)
    (hchartLimit : ∀ i,
      chartNumeratorLimit (fun _x : X => (1 : ℝ)) i =
        ∫ s, partition.trace i s *
          baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)
    (hconstantDenominator_pos :
      0 < ∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace) :
    Tendsto kernel.evidence (𝓝[>] (0 : ℝ))
        (𝓝 (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)) ∧
      (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace) ≠ 0 := by
  refine ⟨?_, ne_of_gt hconstantDenominator_pos⟩
  exact certifiedStaticAtlas_denominator_tendsto_of_constant_reassembly certificate
    kernel transport htransport baseMeasureForTrace partition chartNumeratorLimit
    baseCoefficient hlocalLimit hchartDom hcemetery hbaseIntegrable hchartLimit

/-- Positivity criterion for the constant-one denominator coefficient.  In a
geometric instantiation this is the usual requirement that the limiting
base-density for the selected fibre is nonnegative and has positive support
mass; the integral positivity is then a consequence, not a separate scalar
postulate. -/
theorem constantBaseCoefficient_integral_pos_of_support
    {Base X : Type*} [MeasurableSpace Base] [PseudoMetricSpace X]
    (baseMeasureForTrace : Measure Base)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    (hbaseIntegrable :
      Integrable (baseCoefficient (fun _x : X => (1 : ℝ))) baseMeasureForTrace)
    (hbase_nonneg :
      0 ≤ᵐ[baseMeasureForTrace] baseCoefficient (fun _x : X => (1 : ℝ)))
    (hsupport_pos :
      0 < baseMeasureForTrace (Function.support (baseCoefficient (fun _x : X => (1 : ℝ))))) :
    0 < ∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace :=
  (integral_pos_iff_support_of_nonneg_ae hbase_nonneg hbaseIntegrable).2 hsupport_pos

/-- A live positive-measure base set is a geometric way to prove positive
support for the constant-one base coefficient.  This is the bridge a future
nonlinear fibre instantiation should use: exhibit an actual selected base
region where the limiting density is nonzero, instead of postulating
positive support measure directly. -/
theorem constantBaseCoefficient_support_pos_of_live_set
    {Base X : Type*} [MeasurableSpace Base]
    (baseMeasureForTrace : Measure Base)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    {liveSet : Set Base}
    (hlive_pos : 0 < baseMeasureForTrace liveSet)
    (hlive_subset :
      liveSet ⊆ Function.support (baseCoefficient (fun _x : X => (1 : ℝ)))) :
    0 < baseMeasureForTrace (Function.support (baseCoefficient (fun _x : X => (1 : ℝ)))) :=
  hlive_pos.trans_le (measure_mono hlive_subset)

/-- Pointwise positivity on a live base region is the most concrete way to
produce the support inclusion used by the live-set denominator gate. -/
theorem constantBaseCoefficient_live_set_subset_support_of_pos
    {Base X : Type*}
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    {liveSet : Set Base}
    (hlive_coeff_pos :
      ∀ s ∈ liveSet, 0 < baseCoefficient (fun _x : X => (1 : ℝ)) s) :
    liveSet ⊆ Function.support (baseCoefficient (fun _x : X => (1 : ℝ))) := by
  intro s hs
  exact ne_of_gt (hlive_coeff_pos s hs)

/-- Positive measure plus pointwise positivity on the live base region implies
positive support measure for the constant-one coefficient. -/
theorem constantBaseCoefficient_support_pos_of_positive_live_set
    {Base X : Type*} [MeasurableSpace Base]
    (baseMeasureForTrace : Measure Base)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    {liveSet : Set Base}
    (hlive_pos : 0 < baseMeasureForTrace liveSet)
    (hlive_coeff_pos :
      ∀ s ∈ liveSet, 0 < baseCoefficient (fun _x : X => (1 : ℝ)) s) :
    0 < baseMeasureForTrace (Function.support (baseCoefficient (fun _x : X => (1 : ℝ)))) :=
  constantBaseCoefficient_support_pos_of_live_set baseMeasureForTrace baseCoefficient
    hlive_pos
    (constantBaseCoefficient_live_set_subset_support_of_pos baseCoefficient hlive_coeff_pos)

/-- Positivity of the constant-one denominator coefficient from a live base
set.  Compared with `constantBaseCoefficient_integral_pos_of_support`, this
form is closer to the geometric O2 obligation: prove nonnegative limiting
density and exhibit a positive-measure selected region where it is nonzero. -/
theorem constantBaseCoefficient_integral_pos_of_live_set
    {Base X : Type*} [MeasurableSpace Base] [PseudoMetricSpace X]
    (baseMeasureForTrace : Measure Base)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    {liveSet : Set Base}
    (hbaseIntegrable :
      Integrable (baseCoefficient (fun _x : X => (1 : ℝ))) baseMeasureForTrace)
    (hbase_nonneg :
      0 ≤ᵐ[baseMeasureForTrace] baseCoefficient (fun _x : X => (1 : ℝ)))
    (hlive_pos : 0 < baseMeasureForTrace liveSet)
    (hlive_subset :
      liveSet ⊆ Function.support (baseCoefficient (fun _x : X => (1 : ℝ)))) :
    0 < ∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace :=
  constantBaseCoefficient_integral_pos_of_support baseMeasureForTrace
    baseCoefficient hbaseIntegrable hbase_nonneg
    (constantBaseCoefficient_support_pos_of_live_set baseMeasureForTrace
      baseCoefficient hlive_pos hlive_subset)

/-- Positivity of the constant-one denominator coefficient from pointwise
positivity on a positive-measure live base region.  This is the preferred
geometric scalar-positivity bridge for future nonlinear fibre instantiations. -/
theorem constantBaseCoefficient_integral_pos_of_positive_live_set
    {Base X : Type*} [MeasurableSpace Base] [PseudoMetricSpace X]
    (baseMeasureForTrace : Measure Base)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    {liveSet : Set Base}
    (hbaseIntegrable :
      Integrable (baseCoefficient (fun _x : X => (1 : ℝ))) baseMeasureForTrace)
    (hbase_nonneg :
      0 ≤ᵐ[baseMeasureForTrace] baseCoefficient (fun _x : X => (1 : ℝ)))
    (hlive_pos : 0 < baseMeasureForTrace liveSet)
    (hlive_coeff_pos :
      ∀ s ∈ liveSet, 0 < baseCoefficient (fun _x : X => (1 : ℝ)) s) :
    0 < ∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace :=
  constantBaseCoefficient_integral_pos_of_live_set baseMeasureForTrace
    baseCoefficient hbaseIntegrable hbase_nonneg hlive_pos
    (constantBaseCoefficient_live_set_subset_support_of_pos baseCoefficient hlive_coeff_pos)

/-- Static-atlas denominator calibration using a support-mass positivity
criterion for the constant-one base coefficient. -/
theorem certifiedStaticAtlas_denominator_calibration_package_of_constant_support
    {Source Target Base X : Type*} [MeasurableSpace Source]
    [NormedAddCommGroup Target] [MeasurableSpace Target] [MeasurableSpace Base]
    {baseMeasure : Measure Source}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) baseMeasure)
    (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X) (htransport : ∀ epsilon, Measurable (transport epsilon))
    (baseMeasureForTrace : Measure Base) (partition : BaseTracePartition baseMeasureForTrace)
    (chartNumeratorLimit : (X → ℝ) → ℕ → ℝ)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    (hlocalLimit : ∀ i,
      Tendsto (fun epsilon : ℝ =>
        allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i)
        (𝓝[>] (0 : ℝ)) (𝓝 (chartNumeratorLimit (fun _x : X => (1 : ℝ)) i)))
    (hchartDom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
        ‖allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i‖ ≤
          certificate.allocatedGeometricMass i)
    (hcemetery :
      Tendsto (fun epsilon : ℝ =>
        cemeteryTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hbaseIntegrable :
      Integrable (baseCoefficient (fun _x : X => (1 : ℝ))) baseMeasureForTrace)
    (hchartLimit : ∀ i,
      chartNumeratorLimit (fun _x : X => (1 : ℝ)) i =
        ∫ s, partition.trace i s *
          baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)
    (hbase_nonneg :
      0 ≤ᵐ[baseMeasureForTrace] baseCoefficient (fun _x : X => (1 : ℝ)))
    (hsupport_pos :
      0 < baseMeasureForTrace (Function.support (baseCoefficient (fun _x : X => (1 : ℝ))))) :
    Tendsto kernel.evidence (𝓝[>] (0 : ℝ))
        (𝓝 (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)) ∧
      (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace) ≠ 0 := by
  exact certifiedStaticAtlas_denominator_calibration_package certificate kernel
    transport htransport baseMeasureForTrace partition chartNumeratorLimit
    baseCoefficient hlocalLimit hchartDom hcemetery hbaseIntegrable hchartLimit
    (constantBaseCoefficient_integral_pos_of_support baseMeasureForTrace
      baseCoefficient hbaseIntegrable hbase_nonneg hsupport_pos)

/-- Static-atlas denominator calibration using a concrete live selected base
set.  This removes the need to supply positive support measure directly:
the geometry may instead provide a positive-measure set lying inside the
constant-one coefficient support. -/
theorem certifiedStaticAtlas_denominator_calibration_package_of_constant_live_set
    {Source Target Base X : Type*} [MeasurableSpace Source]
    [NormedAddCommGroup Target] [MeasurableSpace Target] [MeasurableSpace Base]
    {baseMeasure : Measure Source}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) baseMeasure)
    (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X) (htransport : ∀ epsilon, Measurable (transport epsilon))
    (baseMeasureForTrace : Measure Base) (partition : BaseTracePartition baseMeasureForTrace)
    (chartNumeratorLimit : (X → ℝ) → ℕ → ℝ)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    {liveSet : Set Base}
    (hlocalLimit : ∀ i,
      Tendsto (fun epsilon : ℝ =>
        allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i)
        (𝓝[>] (0 : ℝ)) (𝓝 (chartNumeratorLimit (fun _x : X => (1 : ℝ)) i)))
    (hchartDom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
        ‖allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i‖ ≤
          certificate.allocatedGeometricMass i)
    (hcemetery :
      Tendsto (fun epsilon : ℝ =>
        cemeteryTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hbaseIntegrable :
      Integrable (baseCoefficient (fun _x : X => (1 : ℝ))) baseMeasureForTrace)
    (hchartLimit : ∀ i,
      chartNumeratorLimit (fun _x : X => (1 : ℝ)) i =
        ∫ s, partition.trace i s *
          baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)
    (hbase_nonneg :
      0 ≤ᵐ[baseMeasureForTrace] baseCoefficient (fun _x : X => (1 : ℝ)))
    (hlive_pos : 0 < baseMeasureForTrace liveSet)
    (hlive_subset :
      liveSet ⊆ Function.support (baseCoefficient (fun _x : X => (1 : ℝ)))) :
    Tendsto kernel.evidence (𝓝[>] (0 : ℝ))
        (𝓝 (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)) ∧
      (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace) ≠ 0 := by
  exact certifiedStaticAtlas_denominator_calibration_package_of_constant_support
    certificate kernel transport htransport baseMeasureForTrace partition
    chartNumeratorLimit baseCoefficient hlocalLimit hchartDom hcemetery
    hbaseIntegrable hchartLimit hbase_nonneg
    (constantBaseCoefficient_support_pos_of_live_set baseMeasureForTrace
      baseCoefficient hlive_pos hlive_subset)

/-- Static-atlas denominator margin.  Once the constant-one observable has
been reassembled and its limiting base coefficient has positive integral, the
actual finite-noise evidence is eventually bounded below by half of that
limiting integral.  This is the quotient-ready form of denominator
calibration: later posterior estimates can use a concrete small-noise floor
instead of restating the convergence argument. -/
theorem certifiedStaticAtlas_evidence_eventually_half_of_constant_reassembly
    {Source Target Base X : Type*} [MeasurableSpace Source]
    [NormedAddCommGroup Target] [MeasurableSpace Target] [MeasurableSpace Base]
    {baseMeasure : Measure Source}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) baseMeasure)
    (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X) (htransport : ∀ epsilon, Measurable (transport epsilon))
    (baseMeasureForTrace : Measure Base) (partition : BaseTracePartition baseMeasureForTrace)
    (chartNumeratorLimit : (X → ℝ) → ℕ → ℝ)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    (hlocalLimit : ∀ i,
      Tendsto (fun epsilon : ℝ =>
        allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i)
        (𝓝[>] (0 : ℝ)) (𝓝 (chartNumeratorLimit (fun _x : X => (1 : ℝ)) i)))
    (hchartDom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
        ‖allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i‖ ≤
          certificate.allocatedGeometricMass i)
    (hcemetery :
      Tendsto (fun epsilon : ℝ =>
        cemeteryTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hbaseIntegrable :
      Integrable (baseCoefficient (fun _x : X => (1 : ℝ))) baseMeasureForTrace)
    (hchartLimit : ∀ i,
      chartNumeratorLimit (fun _x : X => (1 : ℝ)) i =
        ∫ s, partition.trace i s *
          baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)
    (hconstantDenominator_pos :
      0 < ∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace) / 2 <
        kernel.evidence epsilon ∧
      0 < kernel.evidence epsilon := by
  let denominatorLimit : ℝ :=
    ∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace
  have hcalibration :=
    certifiedStaticAtlas_denominator_calibration_package certificate kernel
      transport htransport baseMeasureForTrace partition chartNumeratorLimit
      baseCoefficient hlocalLimit hchartDom hcemetery hbaseIntegrable
      hchartLimit hconstantDenominator_pos
  have hhalf_lt : denominatorLimit / 2 < denominatorLimit := by
    have hpos : 0 < denominatorLimit := by
      simpa [denominatorLimit] using hconstantDenominator_pos
    linarith
  have hhalf_pos : 0 < denominatorLimit / 2 := by
    have hpos : 0 < denominatorLimit := by
      simpa [denominatorLimit] using hconstantDenominator_pos
    linarith
  have hmargin : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      denominatorLimit / 2 < kernel.evidence epsilon :=
    hcalibration.1.eventually (Ioi_mem_nhds hhalf_lt)
  filter_upwards [hmargin] with epsilon hmargin_epsilon
  constructor
  · simpa [denominatorLimit] using hmargin_epsilon
  · exact hhalf_pos.trans hmargin_epsilon

/-- Support-mass version of the static denominator margin.  This is the
cleanest current quotient gate: constant-one reassembly plus nonnegative
positive-support base mass yields an eventual positive finite-noise evidence
floor. -/
theorem certifiedStaticAtlas_evidence_eventually_half_of_constant_support
    {Source Target Base X : Type*} [MeasurableSpace Source]
    [NormedAddCommGroup Target] [MeasurableSpace Target] [MeasurableSpace Base]
    {baseMeasure : Measure Source}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) baseMeasure)
    (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X) (htransport : ∀ epsilon, Measurable (transport epsilon))
    (baseMeasureForTrace : Measure Base) (partition : BaseTracePartition baseMeasureForTrace)
    (chartNumeratorLimit : (X → ℝ) → ℕ → ℝ)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    (hlocalLimit : ∀ i,
      Tendsto (fun epsilon : ℝ =>
        allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i)
        (𝓝[>] (0 : ℝ)) (𝓝 (chartNumeratorLimit (fun _x : X => (1 : ℝ)) i)))
    (hchartDom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
        ‖allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i‖ ≤
          certificate.allocatedGeometricMass i)
    (hcemetery :
      Tendsto (fun epsilon : ℝ =>
        cemeteryTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hbaseIntegrable :
      Integrable (baseCoefficient (fun _x : X => (1 : ℝ))) baseMeasureForTrace)
    (hchartLimit : ∀ i,
      chartNumeratorLimit (fun _x : X => (1 : ℝ)) i =
        ∫ s, partition.trace i s *
          baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)
    (hbase_nonneg :
      0 ≤ᵐ[baseMeasureForTrace] baseCoefficient (fun _x : X => (1 : ℝ)))
    (hsupport_pos :
      0 < baseMeasureForTrace (Function.support (baseCoefficient (fun _x : X => (1 : ℝ))))) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace) / 2 <
        kernel.evidence epsilon ∧
      0 < kernel.evidence epsilon := by
  exact certifiedStaticAtlas_evidence_eventually_half_of_constant_reassembly
    certificate kernel transport htransport baseMeasureForTrace partition
    chartNumeratorLimit baseCoefficient hlocalLimit hchartDom hcemetery
    hbaseIntegrable hchartLimit
    (constantBaseCoefficient_integral_pos_of_support baseMeasureForTrace
      baseCoefficient hbaseIntegrable hbase_nonneg hsupport_pos)

/-- Live-set version of the static denominator margin.  A positive-measure
live selected base region inside the constant-one coefficient support is
enough to obtain the eventual finite-noise evidence floor. -/
theorem certifiedStaticAtlas_evidence_eventually_half_of_constant_live_set
    {Source Target Base X : Type*} [MeasurableSpace Source]
    [NormedAddCommGroup Target] [MeasurableSpace Target] [MeasurableSpace Base]
    {baseMeasure : Measure Source}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) baseMeasure)
    (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X) (htransport : ∀ epsilon, Measurable (transport epsilon))
    (baseMeasureForTrace : Measure Base) (partition : BaseTracePartition baseMeasureForTrace)
    (chartNumeratorLimit : (X → ℝ) → ℕ → ℝ)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    {liveSet : Set Base}
    (hlocalLimit : ∀ i,
      Tendsto (fun epsilon : ℝ =>
        allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i)
        (𝓝[>] (0 : ℝ)) (𝓝 (chartNumeratorLimit (fun _x : X => (1 : ℝ)) i)))
    (hchartDom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
        ‖allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i‖ ≤
          certificate.allocatedGeometricMass i)
    (hcemetery :
      Tendsto (fun epsilon : ℝ =>
        cemeteryTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hbaseIntegrable :
      Integrable (baseCoefficient (fun _x : X => (1 : ℝ))) baseMeasureForTrace)
    (hchartLimit : ∀ i,
      chartNumeratorLimit (fun _x : X => (1 : ℝ)) i =
        ∫ s, partition.trace i s *
          baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)
    (hbase_nonneg :
      0 ≤ᵐ[baseMeasureForTrace] baseCoefficient (fun _x : X => (1 : ℝ)))
    (hlive_pos : 0 < baseMeasureForTrace liveSet)
    (hlive_subset :
      liveSet ⊆ Function.support (baseCoefficient (fun _x : X => (1 : ℝ)))) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace) / 2 <
        kernel.evidence epsilon ∧
      0 < kernel.evidence epsilon := by
  exact certifiedStaticAtlas_evidence_eventually_half_of_constant_support
    certificate kernel transport htransport baseMeasureForTrace partition
    chartNumeratorLimit baseCoefficient hlocalLimit hchartDom hcemetery
    hbaseIntegrable hchartLimit hbase_nonneg
    (constantBaseCoefficient_support_pos_of_live_set baseMeasureForTrace
      baseCoefficient hlive_pos hlive_subset)

/-- Support-mass static quotient error gate.  This composes the certified
constant-one evidence floor with the quantitative normalized-observable
estimate from `P1ActualPosteriorAssembly`.  A future O2 instantiation only
has to supply actual numerator and denominator remainders; the small-noise
denominator floor is no longer an extra hypothesis. -/
theorem certifiedStaticAtlas_normalizedObservable_error_bound_eventually_of_constant_support
    {Source Target Base X : Type*} [MeasurableSpace Source]
    [NormedAddCommGroup Target] [MeasurableSpace Target] [MeasurableSpace Base]
    {baseMeasure : Measure Source}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) baseMeasure)
    (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X) (htransport : ∀ epsilon, Measurable (transport epsilon))
    (baseMeasureForTrace : Measure Base) (partition : BaseTracePartition baseMeasureForTrace)
    (chartNumeratorLimit : (X → ℝ) → ℕ → ℝ)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    (numerator : ℝ → ℝ) (numeratorLimit : ℝ)
    (numeratorError denominatorError : ℝ → ℝ)
    (hlocalLimit : ∀ i,
      Tendsto (fun epsilon : ℝ =>
        allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i)
        (𝓝[>] (0 : ℝ)) (𝓝 (chartNumeratorLimit (fun _x : X => (1 : ℝ)) i)))
    (hchartDom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
        ‖allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i‖ ≤
          certificate.allocatedGeometricMass i)
    (hcemetery :
      Tendsto (fun epsilon : ℝ =>
        cemeteryTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hbaseIntegrable :
      Integrable (baseCoefficient (fun _x : X => (1 : ℝ))) baseMeasureForTrace)
    (hchartLimit : ∀ i,
      chartNumeratorLimit (fun _x : X => (1 : ℝ)) i =
        ∫ s, partition.trace i s *
          baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)
    (hbase_nonneg :
      0 ≤ᵐ[baseMeasureForTrace] baseCoefficient (fun _x : X => (1 : ℝ)))
    (hsupport_pos :
      0 < baseMeasureForTrace (Function.support (baseCoefficient (fun _x : X => (1 : ℝ)))))
    (hnumeratorError : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |numerator epsilon - numeratorLimit| ≤ numeratorError epsilon)
    (hdenominatorError : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |kernel.evidence epsilon -
        (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)| ≤
          denominatorError epsilon) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |numerator epsilon / kernel.evidence epsilon -
          numeratorLimit /
            (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)| ≤
        (2 / (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)) *
            numeratorError epsilon +
          (2 * |numeratorLimit| /
              (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace) ^ 2) *
            denominatorError epsilon := by
  let denominatorLimit : ℝ :=
    ∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace
  have hdenominatorLimit : 0 < denominatorLimit := by
    exact constantBaseCoefficient_integral_pos_of_support baseMeasureForTrace
      baseCoefficient hbaseIntegrable hbase_nonneg hsupport_pos
  have hfloor_strict :=
    certifiedStaticAtlas_evidence_eventually_half_of_constant_support
      certificate kernel transport htransport baseMeasureForTrace partition
      chartNumeratorLimit baseCoefficient hlocalLimit hchartDom hcemetery
      hbaseIntegrable hchartLimit hbase_nonneg hsupport_pos
  have hfloor : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      denominatorLimit / 2 ≤ kernel.evidence epsilon := by
    filter_upwards [hfloor_strict] with epsilon hmargin
    exact (by simpa [denominatorLimit] using hmargin.1.le)
  have hdenerr : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |kernel.evidence epsilon - denominatorLimit| ≤ denominatorError epsilon := by
    simpa [denominatorLimit] using hdenominatorError
  simpa [denominatorLimit] using
    (VPSP.P1ActualPosteriorAssembly.normalizedObservable_error_bound_eventually
      numerator kernel.evidence numeratorLimit denominatorLimit
      numeratorError denominatorError hdenominatorLimit hfloor hnumeratorError
      hdenerr)

/-- Live-set static quotient error gate.  This is the geometric-entry
version of `certifiedStaticAtlas_normalizedObservable_error_bound_eventually_of_constant_support`:
positive support is derived from a live selected base region. -/
theorem certifiedStaticAtlas_normalizedObservable_error_bound_eventually_of_constant_live_set
    {Source Target Base X : Type*} [MeasurableSpace Source]
    [NormedAddCommGroup Target] [MeasurableSpace Target] [MeasurableSpace Base]
    {baseMeasure : Measure Source}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) baseMeasure)
    (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X) (htransport : ∀ epsilon, Measurable (transport epsilon))
    (baseMeasureForTrace : Measure Base) (partition : BaseTracePartition baseMeasureForTrace)
    (chartNumeratorLimit : (X → ℝ) → ℕ → ℝ)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    (numerator : ℝ → ℝ) (numeratorLimit : ℝ)
    (numeratorError denominatorError : ℝ → ℝ)
    {liveSet : Set Base}
    (hlocalLimit : ∀ i,
      Tendsto (fun epsilon : ℝ =>
        allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i)
        (𝓝[>] (0 : ℝ)) (𝓝 (chartNumeratorLimit (fun _x : X => (1 : ℝ)) i)))
    (hchartDom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
        ‖allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i‖ ≤
          certificate.allocatedGeometricMass i)
    (hcemetery :
      Tendsto (fun epsilon : ℝ =>
        cemeteryTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hbaseIntegrable :
      Integrable (baseCoefficient (fun _x : X => (1 : ℝ))) baseMeasureForTrace)
    (hchartLimit : ∀ i,
      chartNumeratorLimit (fun _x : X => (1 : ℝ)) i =
        ∫ s, partition.trace i s *
          baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)
    (hbase_nonneg :
      0 ≤ᵐ[baseMeasureForTrace] baseCoefficient (fun _x : X => (1 : ℝ)))
    (hlive_pos : 0 < baseMeasureForTrace liveSet)
    (hlive_subset :
      liveSet ⊆ Function.support (baseCoefficient (fun _x : X => (1 : ℝ))))
    (hnumeratorError : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |numerator epsilon - numeratorLimit| ≤ numeratorError epsilon)
    (hdenominatorError : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |kernel.evidence epsilon -
        (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)| ≤
          denominatorError epsilon) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |numerator epsilon / kernel.evidence epsilon -
          numeratorLimit /
            (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)| ≤
        (2 / (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)) *
            numeratorError epsilon +
          (2 * |numeratorLimit| /
              (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace) ^ 2) *
            denominatorError epsilon := by
  exact certifiedStaticAtlas_normalizedObservable_error_bound_eventually_of_constant_support
    certificate kernel transport htransport baseMeasureForTrace partition
    chartNumeratorLimit baseCoefficient numerator numeratorLimit numeratorError
    denominatorError hlocalLimit hchartDom hcemetery hbaseIntegrable
    hchartLimit hbase_nonneg
    (constantBaseCoefficient_support_pos_of_live_set baseMeasureForTrace
      baseCoefficient hlive_pos hlive_subset)
    hnumeratorError hdenominatorError

/-- Support-mass static convergence gate from quantitative remainders.  This
is the convergence-level companion to
`certifiedStaticAtlas_normalizedObservable_error_bound_eventually_of_constant_support`.
It turns actual numerator and denominator remainders tending to zero into the
normalized posterior observable limit, while deriving the denominator floor
from the same constant-one support-mass calibration. -/
theorem certifiedStaticAtlas_normalizedObservable_tendsto_of_constant_support_error_bounds
    {Source Target Base X : Type*} [MeasurableSpace Source]
    [NormedAddCommGroup Target] [MeasurableSpace Target] [MeasurableSpace Base]
    {baseMeasure : Measure Source}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) baseMeasure)
    (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X) (htransport : ∀ epsilon, Measurable (transport epsilon))
    (baseMeasureForTrace : Measure Base) (partition : BaseTracePartition baseMeasureForTrace)
    (chartNumeratorLimit : (X → ℝ) → ℕ → ℝ)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    (numerator : ℝ → ℝ) (numeratorLimit : ℝ)
    (numeratorError denominatorError : ℝ → ℝ)
    (hlocalLimit : ∀ i,
      Tendsto (fun epsilon : ℝ =>
        allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i)
        (𝓝[>] (0 : ℝ)) (𝓝 (chartNumeratorLimit (fun _x : X => (1 : ℝ)) i)))
    (hchartDom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
        ‖allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i‖ ≤
          certificate.allocatedGeometricMass i)
    (hcemetery :
      Tendsto (fun epsilon : ℝ =>
        cemeteryTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hbaseIntegrable :
      Integrable (baseCoefficient (fun _x : X => (1 : ℝ))) baseMeasureForTrace)
    (hchartLimit : ∀ i,
      chartNumeratorLimit (fun _x : X => (1 : ℝ)) i =
        ∫ s, partition.trace i s *
          baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)
    (hbase_nonneg :
      0 ≤ᵐ[baseMeasureForTrace] baseCoefficient (fun _x : X => (1 : ℝ)))
    (hsupport_pos :
      0 < baseMeasureForTrace (Function.support (baseCoefficient (fun _x : X => (1 : ℝ)))))
    (hnumeratorError : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |numerator epsilon - numeratorLimit| ≤ numeratorError epsilon)
    (hdenominatorError : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |kernel.evidence epsilon -
        (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)| ≤
          denominatorError epsilon)
    (hnumeratorError_tendsto :
      Tendsto numeratorError (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hdenominatorError_tendsto :
      Tendsto denominatorError (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun epsilon : ℝ => numerator epsilon / kernel.evidence epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (numeratorLimit /
        (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace))) := by
  let denominatorLimit : ℝ :=
    ∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace
  have hdenominatorLimit : 0 < denominatorLimit := by
    exact constantBaseCoefficient_integral_pos_of_support baseMeasureForTrace
      baseCoefficient hbaseIntegrable hbase_nonneg hsupport_pos
  have hfloor_strict :=
    certifiedStaticAtlas_evidence_eventually_half_of_constant_support
      certificate kernel transport htransport baseMeasureForTrace partition
      chartNumeratorLimit baseCoefficient hlocalLimit hchartDom hcemetery
      hbaseIntegrable hchartLimit hbase_nonneg hsupport_pos
  have hfloor : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      denominatorLimit / 2 ≤ kernel.evidence epsilon := by
    filter_upwards [hfloor_strict] with epsilon hmargin
    exact (by simpa [denominatorLimit] using hmargin.1.le)
  have hdenerr : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |kernel.evidence epsilon - denominatorLimit| ≤ denominatorError epsilon := by
    simpa [denominatorLimit] using hdenominatorError
  simpa [denominatorLimit] using
    (VPSP.P1ActualPosteriorAssembly.normalizedObservable_tendsto_of_eventual_error_bounds
      numerator kernel.evidence numeratorLimit denominatorLimit numeratorError
      denominatorError hdenominatorLimit hfloor hnumeratorError hdenerr
      hnumeratorError_tendsto hdenominatorError_tendsto)

/-- Live-set static convergence gate from quantitative remainders.  This is
the preferred O2 quotient-convergence entry point once the geometry supplies a
positive-measure live base set instead of a prepackaged positive-support
assumption. -/
theorem certifiedStaticAtlas_normalizedObservable_tendsto_of_constant_live_set_error_bounds
    {Source Target Base X : Type*} [MeasurableSpace Source]
    [NormedAddCommGroup Target] [MeasurableSpace Target] [MeasurableSpace Base]
    {baseMeasure : Measure Source}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) baseMeasure)
    (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X) (htransport : ∀ epsilon, Measurable (transport epsilon))
    (baseMeasureForTrace : Measure Base) (partition : BaseTracePartition baseMeasureForTrace)
    (chartNumeratorLimit : (X → ℝ) → ℕ → ℝ)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    (numerator : ℝ → ℝ) (numeratorLimit : ℝ)
    (numeratorError denominatorError : ℝ → ℝ)
    {liveSet : Set Base}
    (hlocalLimit : ∀ i,
      Tendsto (fun epsilon : ℝ =>
        allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i)
        (𝓝[>] (0 : ℝ)) (𝓝 (chartNumeratorLimit (fun _x : X => (1 : ℝ)) i)))
    (hchartDom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
        ‖allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i‖ ≤
          certificate.allocatedGeometricMass i)
    (hcemetery :
      Tendsto (fun epsilon : ℝ =>
        cemeteryTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hbaseIntegrable :
      Integrable (baseCoefficient (fun _x : X => (1 : ℝ))) baseMeasureForTrace)
    (hchartLimit : ∀ i,
      chartNumeratorLimit (fun _x : X => (1 : ℝ)) i =
        ∫ s, partition.trace i s *
          baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)
    (hbase_nonneg :
      0 ≤ᵐ[baseMeasureForTrace] baseCoefficient (fun _x : X => (1 : ℝ)))
    (hlive_pos : 0 < baseMeasureForTrace liveSet)
    (hlive_subset :
      liveSet ⊆ Function.support (baseCoefficient (fun _x : X => (1 : ℝ))))
    (hnumeratorError : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |numerator epsilon - numeratorLimit| ≤ numeratorError epsilon)
    (hdenominatorError : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |kernel.evidence epsilon -
        (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)| ≤
          denominatorError epsilon)
    (hnumeratorError_tendsto :
      Tendsto numeratorError (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hdenominatorError_tendsto :
      Tendsto denominatorError (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun epsilon : ℝ => numerator epsilon / kernel.evidence epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (numeratorLimit /
        (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace))) := by
  exact certifiedStaticAtlas_normalizedObservable_tendsto_of_constant_support_error_bounds
    certificate kernel transport htransport baseMeasureForTrace partition
    chartNumeratorLimit baseCoefficient numerator numeratorLimit numeratorError
    denominatorError hlocalLimit hchartDom hcemetery hbaseIntegrable
    hchartLimit hbase_nonneg
    (constantBaseCoefficient_support_pos_of_live_set baseMeasureForTrace
      baseCoefficient hlive_pos hlive_subset)
    hnumeratorError hdenominatorError hnumeratorError_tendsto
    hdenominatorError_tendsto

/-- **Certified physical-atlas posterior-law theorem.**

This is the exact narrowed P1 theorem class currently supported by the Lean
tree.  It proves a real bounded-Lipschitz posterior-law limit for actual
finite-noise pushed posterior measures once the remaining geometric inputs
are supplied.  The theorem is intentionally conditional on those geometric
inputs; it is not a claim that every clean fibre supplies them. -/
theorem certifiedPhysicalAtlas_posteriorLaw_package
    {Source Target Base X : Type*} [MeasurableSpace Source]
    [NormedAddCommGroup Target] [MeasurableSpace Target] [MeasurableSpace Base]
    {baseMeasure : Measure Source}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) baseMeasure)
    (kernel : NormalizedPosteriorKernel baseMeasure)
    (allocation : PhysicalTubeAllocation Source)
    (transport : ℝ → Source → X) (htransport : ∀ epsilon, Measurable (transport epsilon))
    (cemeteryPoint : X)
    (htransport_cemetery : ∀ epsilon x, x ∈ allocation.cemetery epsilon →
      transport epsilon x = cemeteryPoint)
    (baseMeasureForTrace : Measure Base) (partition : BaseTracePartition baseMeasureForTrace)
    (limitLaw : Measure X)
    (chartNumeratorLimit : (X → ℝ) → ℕ → ℝ)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    (denominatorLimit : ℝ)
    (hlocalLimit : ∀ test : X → ℝ, IsUnitBoundedLipschitz test → ∀ i,
      Tendsto (fun epsilon : ℝ =>
        allocatedTubeNumerator allocation kernel transport test epsilon i)
        (𝓝[>] (0 : ℝ)) (𝓝 (chartNumeratorLimit test i)))
    (hchartDom : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
        ‖allocatedTubeNumerator allocation kernel transport test epsilon i‖ ≤
          certificate.allocatedGeometricMass i)
    (hcemetery : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      Tendsto (fun epsilon : ℝ => cemeteryTubeNumerator allocation kernel transport test epsilon)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hdenominator : Tendsto kernel.evidence (𝓝[>] (0 : ℝ)) (𝓝 denominatorLimit))
    (hdenominator_ne : denominatorLimit ≠ 0)
    (hbaseIntegrable : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      Integrable (baseCoefficient test) baseMeasureForTrace)
    (hchartLimit : ∀ test : X → ℝ, IsUnitBoundedLipschitz test → ∀ i,
      chartNumeratorLimit test i =
        ∫ s, partition.trace i s * baseCoefficient test s ∂baseMeasureForTrace)
    (hlimitLaw : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      (∫ x, test x ∂limitLaw) =
        (∫ s, baseCoefficient test s ∂baseMeasureForTrace) / denominatorLimit) :
    (∀ epsilon : ℝ,
      IsProbabilityMeasure (pushedPosteriorLaw kernel transport epsilon)) ∧
    BoundedLipschitzConverges
      (fun epsilon => pushedPosteriorLaw kernel transport epsilon) limitLaw ∧
    Summable certificate.allocatedGeometricMass ∧
    Tendsto (fun N : ℕ => ∑' i : ℕ, certificate.allocatedGeometricMass (i + N))
      atTop (𝓝 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro epsilon
    exact pushedPosteriorLaw_isProbability kernel transport htransport epsilon
  · exact boundedLipschitzConverges_of_actualTracePartitionedTubeAllocation
      certificate kernel allocation transport htransport cemeteryPoint
      htransport_cemetery baseMeasureForTrace partition limitLaw
      chartNumeratorLimit baseCoefficient denominatorLimit hlocalLimit
      hchartDom hcemetery hdenominator hdenominator_ne hbaseIntegrable
      hchartLimit hlimitLaw
  · exact certificate.allocatedGeometricMass_summable
  · exact certificate.allocatedGeometricMass_tail_tendsto_zero

/-- Static-atlas specialization of
`certifiedPhysicalAtlas_posteriorLaw_package`.  Once a single-integral atlas
certificate is available, the physical allocation is no longer an independent
input: it is the canonical least-index allocation of the certificate's atlas
and its literal complement. -/
theorem certifiedStaticAtlas_posteriorLaw_package
    {Source Target Base X : Type*} [MeasurableSpace Source]
    [NormedAddCommGroup Target] [MeasurableSpace Target] [MeasurableSpace Base]
    {baseMeasure : Measure Source}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) baseMeasure)
    (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X) (htransport : ∀ epsilon, Measurable (transport epsilon))
    (cemeteryPoint : X)
    (htransport_cemetery : ∀ epsilon x, x ∈ atlasOutside certificate.atlas →
      transport epsilon x = cemeteryPoint)
    (baseMeasureForTrace : Measure Base) (partition : BaseTracePartition baseMeasureForTrace)
    (limitLaw : Measure X)
    (chartNumeratorLimit : (X → ℝ) → ℕ → ℝ)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    (denominatorLimit : ℝ)
    (hlocalLimit : ∀ test : X → ℝ, IsUnitBoundedLipschitz test → ∀ i,
      Tendsto (fun epsilon : ℝ =>
        allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport test epsilon i)
        (𝓝[>] (0 : ℝ)) (𝓝 (chartNumeratorLimit test i)))
    (hchartDom : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
        ‖allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport test epsilon i‖ ≤
          certificate.allocatedGeometricMass i)
    (hcemetery : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      Tendsto (fun epsilon : ℝ =>
        cemeteryTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport test epsilon)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hdenominator : Tendsto kernel.evidence (𝓝[>] (0 : ℝ)) (𝓝 denominatorLimit))
    (hdenominator_ne : denominatorLimit ≠ 0)
    (hbaseIntegrable : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      Integrable (baseCoefficient test) baseMeasureForTrace)
    (hchartLimit : ∀ test : X → ℝ, IsUnitBoundedLipschitz test → ∀ i,
      chartNumeratorLimit test i =
        ∫ s, partition.trace i s * baseCoefficient test s ∂baseMeasureForTrace)
    (hlimitLaw : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      (∫ x, test x ∂limitLaw) =
        (∫ s, baseCoefficient test s ∂baseMeasureForTrace) / denominatorLimit) :
    (∀ epsilon : ℝ,
      IsProbabilityMeasure (pushedPosteriorLaw kernel transport epsilon)) ∧
    BoundedLipschitzConverges
      (fun epsilon => pushedPosteriorLaw kernel transport epsilon) limitLaw ∧
    Summable certificate.allocatedGeometricMass ∧
    Tendsto (fun N : ℕ => ∑' i : ℕ, certificate.allocatedGeometricMass (i + N))
      atTop (𝓝 0) := by
  exact certifiedPhysicalAtlas_posteriorLaw_package certificate kernel
    (staticAtlasPhysicalTubeAllocation certificate) transport htransport
    cemeteryPoint
    (fun epsilon x hx => by
      exact htransport_cemetery epsilon x hx)
    baseMeasureForTrace partition limitLaw chartNumeratorLimit baseCoefficient
    denominatorLimit hlocalLimit hchartDom hcemetery hdenominator
    hdenominator_ne hbaseIntegrable hchartLimit hlimitLaw

/-- Static-atlas posterior-law package with the denominator derived from the
constant-one observable and nonvanishing derived from positivity of the same
base coefficient integral.  This is the preferred static specialization when
the constant-observable chart/COV and cemetery estimates are supplied by the
same geometry as the bounded-Lipschitz tests. -/
theorem certifiedStaticAtlas_posteriorLaw_package_of_constant_reassembly
    {Source Target Base X : Type*} [MeasurableSpace Source]
    [NormedAddCommGroup Target] [MeasurableSpace Target] [MeasurableSpace Base]
    {baseMeasure : Measure Source}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) baseMeasure)
    (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X) (htransport : ∀ epsilon, Measurable (transport epsilon))
    (cemeteryPoint : X)
    (htransport_cemetery : ∀ epsilon x, x ∈ atlasOutside certificate.atlas →
      transport epsilon x = cemeteryPoint)
    (baseMeasureForTrace : Measure Base) (partition : BaseTracePartition baseMeasureForTrace)
    (limitLaw : Measure X)
    (chartNumeratorLimit : (X → ℝ) → ℕ → ℝ)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    (hlocalLimit : ∀ test : X → ℝ, IsUnitBoundedLipschitz test → ∀ i,
      Tendsto (fun epsilon : ℝ =>
        allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport test epsilon i)
        (𝓝[>] (0 : ℝ)) (𝓝 (chartNumeratorLimit test i)))
    (hchartDom : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
        ‖allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport test epsilon i‖ ≤
          certificate.allocatedGeometricMass i)
    (hcemetery : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      Tendsto (fun epsilon : ℝ =>
        cemeteryTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport test epsilon)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hbaseIntegrable : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      Integrable (baseCoefficient test) baseMeasureForTrace)
    (hchartLimit : ∀ test : X → ℝ, IsUnitBoundedLipschitz test → ∀ i,
      chartNumeratorLimit test i =
        ∫ s, partition.trace i s * baseCoefficient test s ∂baseMeasureForTrace)
    (hconstantDenominator_pos :
      0 < ∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)
    (hlimitLaw : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      (∫ x, test x ∂limitLaw) =
        (∫ s, baseCoefficient test s ∂baseMeasureForTrace) /
          (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)) :
    (∀ epsilon : ℝ,
      IsProbabilityMeasure (pushedPosteriorLaw kernel transport epsilon)) ∧
    BoundedLipschitzConverges
      (fun epsilon => pushedPosteriorLaw kernel transport epsilon) limitLaw ∧
    Summable certificate.allocatedGeometricMass ∧
    Tendsto (fun N : ℕ => ∑' i : ℕ, certificate.allocatedGeometricMass (i + N))
      atTop (𝓝 0) := by
  let constantTest : X → ℝ := fun _x => (1 : ℝ)
  have htest : IsUnitBoundedLipschitz constantTest :=
    constantOne_isUnitBoundedLipschitz
  have hcalibration :=
    certifiedStaticAtlas_denominator_calibration_package certificate kernel
      transport htransport baseMeasureForTrace partition chartNumeratorLimit
      baseCoefficient (hlocalLimit constantTest htest)
      (hchartDom constantTest htest) (hcemetery constantTest htest)
      (hbaseIntegrable constantTest htest) (hchartLimit constantTest htest)
      hconstantDenominator_pos
  exact certifiedStaticAtlas_posteriorLaw_package certificate kernel
    transport htransport cemeteryPoint htransport_cemetery
    baseMeasureForTrace partition limitLaw chartNumeratorLimit baseCoefficient
    (∫ s, baseCoefficient constantTest s ∂baseMeasureForTrace)
    hlocalLimit hchartDom hcemetery hcalibration.1 hcalibration.2
    hbaseIntegrable hchartLimit hlimitLaw

/-- Static-atlas posterior-law package using the geometric support-mass
criterion for the constant-one base coefficient.  This is the most explicit
current static entry point: denominator convergence, denominator nonzero, and
posterior-law convergence are all downstream of constant-one reassembly plus
nonnegative positive-support base mass. -/
theorem certifiedStaticAtlas_posteriorLaw_package_of_constant_support
    {Source Target Base X : Type*} [MeasurableSpace Source]
    [NormedAddCommGroup Target] [MeasurableSpace Target] [MeasurableSpace Base]
    {baseMeasure : Measure Source}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) baseMeasure)
    (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X) (htransport : ∀ epsilon, Measurable (transport epsilon))
    (cemeteryPoint : X)
    (htransport_cemetery : ∀ epsilon x, x ∈ atlasOutside certificate.atlas →
      transport epsilon x = cemeteryPoint)
    (baseMeasureForTrace : Measure Base) (partition : BaseTracePartition baseMeasureForTrace)
    (limitLaw : Measure X)
    (chartNumeratorLimit : (X → ℝ) → ℕ → ℝ)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    (hlocalLimit : ∀ test : X → ℝ, IsUnitBoundedLipschitz test → ∀ i,
      Tendsto (fun epsilon : ℝ =>
        allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport test epsilon i)
        (𝓝[>] (0 : ℝ)) (𝓝 (chartNumeratorLimit test i)))
    (hchartDom : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
        ‖allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport test epsilon i‖ ≤
          certificate.allocatedGeometricMass i)
    (hcemetery : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      Tendsto (fun epsilon : ℝ =>
        cemeteryTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport test epsilon)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hbaseIntegrable : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      Integrable (baseCoefficient test) baseMeasureForTrace)
    (hchartLimit : ∀ test : X → ℝ, IsUnitBoundedLipschitz test → ∀ i,
      chartNumeratorLimit test i =
        ∫ s, partition.trace i s * baseCoefficient test s ∂baseMeasureForTrace)
    (hbase_nonneg :
      0 ≤ᵐ[baseMeasureForTrace] baseCoefficient (fun _x : X => (1 : ℝ)))
    (hsupport_pos :
      0 < baseMeasureForTrace (Function.support (baseCoefficient (fun _x : X => (1 : ℝ)))))
    (hlimitLaw : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      (∫ x, test x ∂limitLaw) =
        (∫ s, baseCoefficient test s ∂baseMeasureForTrace) /
          (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)) :
    (∀ epsilon : ℝ,
      IsProbabilityMeasure (pushedPosteriorLaw kernel transport epsilon)) ∧
    BoundedLipschitzConverges
      (fun epsilon => pushedPosteriorLaw kernel transport epsilon) limitLaw ∧
    Summable certificate.allocatedGeometricMass ∧
    Tendsto (fun N : ℕ => ∑' i : ℕ, certificate.allocatedGeometricMass (i + N))
      atTop (𝓝 0) := by
  let constantTest : X → ℝ := fun _x => (1 : ℝ)
  have htest : IsUnitBoundedLipschitz constantTest :=
    constantOne_isUnitBoundedLipschitz
  exact certifiedStaticAtlas_posteriorLaw_package_of_constant_reassembly
    certificate kernel transport htransport cemeteryPoint htransport_cemetery
    baseMeasureForTrace partition limitLaw chartNumeratorLimit baseCoefficient
    hlocalLimit hchartDom hcemetery hbaseIntegrable hchartLimit
    (constantBaseCoefficient_integral_pos_of_support baseMeasureForTrace
      baseCoefficient (hbaseIntegrable constantTest htest) hbase_nonneg hsupport_pos)
    hlimitLaw

/-- Static-atlas posterior-law package using a concrete live selected base set.
This is the closest current Lean entry point to the geometric O2 obligation:
once the nonlinear fibre proof exhibits a positive-measure live base region
inside the constant-one coefficient support, the full static posterior-law
package follows through the support-mass route. -/
theorem certifiedStaticAtlas_posteriorLaw_package_of_constant_live_set
    {Source Target Base X : Type*} [MeasurableSpace Source]
    [NormedAddCommGroup Target] [MeasurableSpace Target] [MeasurableSpace Base]
    {baseMeasure : Measure Source}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) baseMeasure)
    (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X) (htransport : ∀ epsilon, Measurable (transport epsilon))
    (cemeteryPoint : X)
    (htransport_cemetery : ∀ epsilon x, x ∈ atlasOutside certificate.atlas →
      transport epsilon x = cemeteryPoint)
    (baseMeasureForTrace : Measure Base) (partition : BaseTracePartition baseMeasureForTrace)
    (limitLaw : Measure X)
    (chartNumeratorLimit : (X → ℝ) → ℕ → ℝ)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    {liveSet : Set Base}
    (hlocalLimit : ∀ test : X → ℝ, IsUnitBoundedLipschitz test → ∀ i,
      Tendsto (fun epsilon : ℝ =>
        allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport test epsilon i)
        (𝓝[>] (0 : ℝ)) (𝓝 (chartNumeratorLimit test i)))
    (hchartDom : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
        ‖allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport test epsilon i‖ ≤
          certificate.allocatedGeometricMass i)
    (hcemetery : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      Tendsto (fun epsilon : ℝ =>
        cemeteryTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport test epsilon)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hbaseIntegrable : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      Integrable (baseCoefficient test) baseMeasureForTrace)
    (hchartLimit : ∀ test : X → ℝ, IsUnitBoundedLipschitz test → ∀ i,
      chartNumeratorLimit test i =
        ∫ s, partition.trace i s * baseCoefficient test s ∂baseMeasureForTrace)
    (hbase_nonneg :
      0 ≤ᵐ[baseMeasureForTrace] baseCoefficient (fun _x : X => (1 : ℝ)))
    (hlive_pos : 0 < baseMeasureForTrace liveSet)
    (hlive_subset :
      liveSet ⊆ Function.support (baseCoefficient (fun _x : X => (1 : ℝ))))
    (hlimitLaw : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      (∫ x, test x ∂limitLaw) =
        (∫ s, baseCoefficient test s ∂baseMeasureForTrace) /
          (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)) :
    (∀ epsilon : ℝ,
      IsProbabilityMeasure (pushedPosteriorLaw kernel transport epsilon)) ∧
    BoundedLipschitzConverges
      (fun epsilon => pushedPosteriorLaw kernel transport epsilon) limitLaw ∧
    Summable certificate.allocatedGeometricMass ∧
    Tendsto (fun N : ℕ => ∑' i : ℕ, certificate.allocatedGeometricMass (i + N))
      atTop (𝓝 0) := by
  exact certifiedStaticAtlas_posteriorLaw_package_of_constant_support
    certificate kernel transport htransport cemeteryPoint htransport_cemetery
    baseMeasureForTrace partition limitLaw chartNumeratorLimit baseCoefficient
    hlocalLimit hchartDom hcemetery hbaseIntegrable hchartLimit hbase_nonneg
    (constantBaseCoefficient_support_pos_of_live_set baseMeasureForTrace
      baseCoefficient hlive_pos hlive_subset)
    hlimitLaw

/-- Static-atlas denominator calibration using pointwise positivity on a
positive-measure live selected base set.  This is the direct geometric-entry
form: the proof derives the required support inclusion rather than asking the
caller to supply it. -/
theorem certifiedStaticAtlas_denominator_calibration_package_of_constant_positive_live_set
    {Source Target Base X : Type*} [MeasurableSpace Source]
    [NormedAddCommGroup Target] [MeasurableSpace Target] [MeasurableSpace Base]
    {baseMeasure : Measure Source}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) baseMeasure)
    (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X) (htransport : ∀ epsilon, Measurable (transport epsilon))
    (baseMeasureForTrace : Measure Base) (partition : BaseTracePartition baseMeasureForTrace)
    (chartNumeratorLimit : (X → ℝ) → ℕ → ℝ)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    {liveSet : Set Base}
    (hlocalLimit : ∀ i,
      Tendsto (fun epsilon : ℝ =>
        allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i)
        (𝓝[>] (0 : ℝ)) (𝓝 (chartNumeratorLimit (fun _x : X => (1 : ℝ)) i)))
    (hchartDom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
        ‖allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i‖ ≤
          certificate.allocatedGeometricMass i)
    (hcemetery :
      Tendsto (fun epsilon : ℝ =>
        cemeteryTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hbaseIntegrable :
      Integrable (baseCoefficient (fun _x : X => (1 : ℝ))) baseMeasureForTrace)
    (hchartLimit : ∀ i,
      chartNumeratorLimit (fun _x : X => (1 : ℝ)) i =
        ∫ s, partition.trace i s *
          baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)
    (hbase_nonneg :
      0 ≤ᵐ[baseMeasureForTrace] baseCoefficient (fun _x : X => (1 : ℝ)))
    (hlive_pos : 0 < baseMeasureForTrace liveSet)
    (hlive_coeff_pos :
      ∀ s ∈ liveSet, 0 < baseCoefficient (fun _x : X => (1 : ℝ)) s) :
    Tendsto kernel.evidence (𝓝[>] (0 : ℝ))
        (𝓝 (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)) ∧
      (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace) ≠ 0 := by
  exact certifiedStaticAtlas_denominator_calibration_package_of_constant_live_set
    certificate kernel transport htransport baseMeasureForTrace partition
    chartNumeratorLimit baseCoefficient hlocalLimit hchartDom hcemetery
    hbaseIntegrable hchartLimit hbase_nonneg hlive_pos
    (constantBaseCoefficient_live_set_subset_support_of_pos baseCoefficient
      hlive_coeff_pos)

/-- Static denominator margin from pointwise positivity on a positive-measure
live base set. -/
theorem certifiedStaticAtlas_evidence_eventually_half_of_constant_positive_live_set
    {Source Target Base X : Type*} [MeasurableSpace Source]
    [NormedAddCommGroup Target] [MeasurableSpace Target] [MeasurableSpace Base]
    {baseMeasure : Measure Source}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) baseMeasure)
    (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X) (htransport : ∀ epsilon, Measurable (transport epsilon))
    (baseMeasureForTrace : Measure Base) (partition : BaseTracePartition baseMeasureForTrace)
    (chartNumeratorLimit : (X → ℝ) → ℕ → ℝ)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    {liveSet : Set Base}
    (hlocalLimit : ∀ i,
      Tendsto (fun epsilon : ℝ =>
        allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i)
        (𝓝[>] (0 : ℝ)) (𝓝 (chartNumeratorLimit (fun _x : X => (1 : ℝ)) i)))
    (hchartDom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
        ‖allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i‖ ≤
          certificate.allocatedGeometricMass i)
    (hcemetery :
      Tendsto (fun epsilon : ℝ =>
        cemeteryTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hbaseIntegrable :
      Integrable (baseCoefficient (fun _x : X => (1 : ℝ))) baseMeasureForTrace)
    (hchartLimit : ∀ i,
      chartNumeratorLimit (fun _x : X => (1 : ℝ)) i =
        ∫ s, partition.trace i s *
          baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)
    (hbase_nonneg :
      0 ≤ᵐ[baseMeasureForTrace] baseCoefficient (fun _x : X => (1 : ℝ)))
    (hlive_pos : 0 < baseMeasureForTrace liveSet)
    (hlive_coeff_pos :
      ∀ s ∈ liveSet, 0 < baseCoefficient (fun _x : X => (1 : ℝ)) s) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace) / 2 <
        kernel.evidence epsilon ∧
      0 < kernel.evidence epsilon := by
  exact certifiedStaticAtlas_evidence_eventually_half_of_constant_live_set
    certificate kernel transport htransport baseMeasureForTrace partition
    chartNumeratorLimit baseCoefficient hlocalLimit hchartDom hcemetery
    hbaseIntegrable hchartLimit hbase_nonneg hlive_pos
    (constantBaseCoefficient_live_set_subset_support_of_pos baseCoefficient
      hlive_coeff_pos)

/-- Static quotient error gate from pointwise positivity on a positive-measure
live base set. -/
theorem certifiedStaticAtlas_normalizedObservable_error_bound_eventually_of_constant_positive_live_set
    {Source Target Base X : Type*} [MeasurableSpace Source]
    [NormedAddCommGroup Target] [MeasurableSpace Target] [MeasurableSpace Base]
    {baseMeasure : Measure Source}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) baseMeasure)
    (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X) (htransport : ∀ epsilon, Measurable (transport epsilon))
    (baseMeasureForTrace : Measure Base) (partition : BaseTracePartition baseMeasureForTrace)
    (chartNumeratorLimit : (X → ℝ) → ℕ → ℝ)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    (numerator : ℝ → ℝ) (numeratorLimit : ℝ)
    (numeratorError denominatorError : ℝ → ℝ)
    {liveSet : Set Base}
    (hlocalLimit : ∀ i,
      Tendsto (fun epsilon : ℝ =>
        allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i)
        (𝓝[>] (0 : ℝ)) (𝓝 (chartNumeratorLimit (fun _x : X => (1 : ℝ)) i)))
    (hchartDom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
        ‖allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i‖ ≤
          certificate.allocatedGeometricMass i)
    (hcemetery :
      Tendsto (fun epsilon : ℝ =>
        cemeteryTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hbaseIntegrable :
      Integrable (baseCoefficient (fun _x : X => (1 : ℝ))) baseMeasureForTrace)
    (hchartLimit : ∀ i,
      chartNumeratorLimit (fun _x : X => (1 : ℝ)) i =
        ∫ s, partition.trace i s *
          baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)
    (hbase_nonneg :
      0 ≤ᵐ[baseMeasureForTrace] baseCoefficient (fun _x : X => (1 : ℝ)))
    (hlive_pos : 0 < baseMeasureForTrace liveSet)
    (hlive_coeff_pos :
      ∀ s ∈ liveSet, 0 < baseCoefficient (fun _x : X => (1 : ℝ)) s)
    (hnumeratorError : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |numerator epsilon - numeratorLimit| ≤ numeratorError epsilon)
    (hdenominatorError : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |kernel.evidence epsilon -
        (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)| ≤
          denominatorError epsilon) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |numerator epsilon / kernel.evidence epsilon -
          numeratorLimit /
            (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)| ≤
        (2 / (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)) *
            numeratorError epsilon +
          (2 * |numeratorLimit| /
              (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace) ^ 2) *
            denominatorError epsilon := by
  exact certifiedStaticAtlas_normalizedObservable_error_bound_eventually_of_constant_live_set
    certificate kernel transport htransport baseMeasureForTrace partition
    chartNumeratorLimit baseCoefficient numerator numeratorLimit numeratorError
    denominatorError hlocalLimit hchartDom hcemetery hbaseIntegrable
    hchartLimit hbase_nonneg hlive_pos
    (constantBaseCoefficient_live_set_subset_support_of_pos baseCoefficient
      hlive_coeff_pos)
    hnumeratorError hdenominatorError

/-- Static quotient convergence gate from pointwise positivity on a
positive-measure live base set. -/
theorem certifiedStaticAtlas_normalizedObservable_tendsto_of_constant_positive_live_set_error_bounds
    {Source Target Base X : Type*} [MeasurableSpace Source]
    [NormedAddCommGroup Target] [MeasurableSpace Target] [MeasurableSpace Base]
    {baseMeasure : Measure Source}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) baseMeasure)
    (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X) (htransport : ∀ epsilon, Measurable (transport epsilon))
    (baseMeasureForTrace : Measure Base) (partition : BaseTracePartition baseMeasureForTrace)
    (chartNumeratorLimit : (X → ℝ) → ℕ → ℝ)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    (numerator : ℝ → ℝ) (numeratorLimit : ℝ)
    (numeratorError denominatorError : ℝ → ℝ)
    {liveSet : Set Base}
    (hlocalLimit : ∀ i,
      Tendsto (fun epsilon : ℝ =>
        allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i)
        (𝓝[>] (0 : ℝ)) (𝓝 (chartNumeratorLimit (fun _x : X => (1 : ℝ)) i)))
    (hchartDom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
        ‖allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon i‖ ≤
          certificate.allocatedGeometricMass i)
    (hcemetery :
      Tendsto (fun epsilon : ℝ =>
        cemeteryTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport (fun _x : X => (1 : ℝ)) epsilon)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hbaseIntegrable :
      Integrable (baseCoefficient (fun _x : X => (1 : ℝ))) baseMeasureForTrace)
    (hchartLimit : ∀ i,
      chartNumeratorLimit (fun _x : X => (1 : ℝ)) i =
        ∫ s, partition.trace i s *
          baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)
    (hbase_nonneg :
      0 ≤ᵐ[baseMeasureForTrace] baseCoefficient (fun _x : X => (1 : ℝ)))
    (hlive_pos : 0 < baseMeasureForTrace liveSet)
    (hlive_coeff_pos :
      ∀ s ∈ liveSet, 0 < baseCoefficient (fun _x : X => (1 : ℝ)) s)
    (hnumeratorError : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |numerator epsilon - numeratorLimit| ≤ numeratorError epsilon)
    (hdenominatorError : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |kernel.evidence epsilon -
        (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)| ≤
          denominatorError epsilon)
    (hnumeratorError_tendsto :
      Tendsto numeratorError (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hdenominatorError_tendsto :
      Tendsto denominatorError (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun epsilon : ℝ => numerator epsilon / kernel.evidence epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (numeratorLimit /
        (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace))) := by
  exact certifiedStaticAtlas_normalizedObservable_tendsto_of_constant_live_set_error_bounds
    certificate kernel transport htransport baseMeasureForTrace partition
    chartNumeratorLimit baseCoefficient numerator numeratorLimit numeratorError
    denominatorError hlocalLimit hchartDom hcemetery hbaseIntegrable
    hchartLimit hbase_nonneg hlive_pos
    (constantBaseCoefficient_live_set_subset_support_of_pos baseCoefficient
      hlive_coeff_pos)
    hnumeratorError hdenominatorError hnumeratorError_tendsto
    hdenominatorError_tendsto

/-- Full static posterior-law package from pointwise positivity on a
positive-measure live base set. -/
theorem certifiedStaticAtlas_posteriorLaw_package_of_constant_positive_live_set
    {Source Target Base X : Type*} [MeasurableSpace Source]
    [NormedAddCommGroup Target] [MeasurableSpace Target] [MeasurableSpace Base]
    {baseMeasure : Measure Source}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) baseMeasure)
    (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X) (htransport : ∀ epsilon, Measurable (transport epsilon))
    (cemeteryPoint : X)
    (htransport_cemetery : ∀ epsilon x, x ∈ atlasOutside certificate.atlas →
      transport epsilon x = cemeteryPoint)
    (baseMeasureForTrace : Measure Base) (partition : BaseTracePartition baseMeasureForTrace)
    (limitLaw : Measure X)
    (chartNumeratorLimit : (X → ℝ) → ℕ → ℝ)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    {liveSet : Set Base}
    (hlocalLimit : ∀ test : X → ℝ, IsUnitBoundedLipschitz test → ∀ i,
      Tendsto (fun epsilon : ℝ =>
        allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport test epsilon i)
        (𝓝[>] (0 : ℝ)) (𝓝 (chartNumeratorLimit test i)))
    (hchartDom : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
        ‖allocatedTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport test epsilon i‖ ≤
          certificate.allocatedGeometricMass i)
    (hcemetery : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      Tendsto (fun epsilon : ℝ =>
        cemeteryTubeNumerator (staticAtlasPhysicalTubeAllocation certificate)
          kernel transport test epsilon)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hbaseIntegrable : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      Integrable (baseCoefficient test) baseMeasureForTrace)
    (hchartLimit : ∀ test : X → ℝ, IsUnitBoundedLipschitz test → ∀ i,
      chartNumeratorLimit test i =
        ∫ s, partition.trace i s * baseCoefficient test s ∂baseMeasureForTrace)
    (hbase_nonneg :
      0 ≤ᵐ[baseMeasureForTrace] baseCoefficient (fun _x : X => (1 : ℝ)))
    (hlive_pos : 0 < baseMeasureForTrace liveSet)
    (hlive_coeff_pos :
      ∀ s ∈ liveSet, 0 < baseCoefficient (fun _x : X => (1 : ℝ)) s)
    (hlimitLaw : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      (∫ x, test x ∂limitLaw) =
        (∫ s, baseCoefficient test s ∂baseMeasureForTrace) /
          (∫ s, baseCoefficient (fun _x : X => (1 : ℝ)) s ∂baseMeasureForTrace)) :
    (∀ epsilon : ℝ,
      IsProbabilityMeasure (pushedPosteriorLaw kernel transport epsilon)) ∧
    BoundedLipschitzConverges
      (fun epsilon => pushedPosteriorLaw kernel transport epsilon) limitLaw ∧
    Summable certificate.allocatedGeometricMass ∧
    Tendsto (fun N : ℕ => ∑' i : ℕ, certificate.allocatedGeometricMass (i + N))
      atTop (𝓝 0) := by
  exact certifiedStaticAtlas_posteriorLaw_package_of_constant_live_set
    certificate kernel transport htransport cemeteryPoint htransport_cemetery
    baseMeasureForTrace partition limitLaw chartNumeratorLimit baseCoefficient
    hlocalLimit hchartDom hcemetery hbaseIntegrable hchartLimit hbase_nonneg
    hlive_pos
    (constantBaseCoefficient_live_set_subset_support_of_pos baseCoefficient
      hlive_coeff_pos)
    hlimitLaw

/-- **Certified physical-atlas tail/complement package.**

The single geometric density supplies countable chart-tail control, while the
literal low-energy cover supplies the exterior likelihood decay.  These are
separate conclusions; neither is smuggled in as an assumed summable envelope
or an assumed complement mass. -/
theorem certifiedPhysicalAtlas_tail_and_complement_package
    {Source Target : Type*} [MeasurableSpace Source]
    [NormedAddCommGroup Target] [MeasurableSpace Target] [BorelSpace Target]
    {baseMeasure : Measure Source} [IsProbabilityMeasure baseMeasure]
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) baseMeasure) :
    Summable certificate.allocatedGeometricMass ∧
    Tendsto (fun N : ℕ => ∑' i : ℕ, certificate.allocatedGeometricMass (i + N))
      atTop (𝓝 0) ∧
    (∀ q : ℕ,
      Tendsto
        (rescaledAtlasOutsideLikelihoodMass baseMeasure certificate.forward certificate.target
          certificate.atlas q)
        (𝓝[>] (0 : ℝ)) (𝓝 0)) := by
  refine ⟨certificate.allocatedGeometricMass_summable,
    certificate.allocatedGeometricMass_tail_tendsto_zero, ?_⟩
  intro q
  exact certificate.rescaled_literalComplement_tendsto_zero q

end

end VPSP.P1CertifiedPhysicalAtlasTheorem

#print axioms VPSP.P1CertifiedPhysicalAtlasTheorem.certifiedPhysicalAtlas_posteriorLaw_package
#print axioms VPSP.P1CertifiedPhysicalAtlasTheorem.certifiedStaticAtlas_denominator_tendsto_of_constant_reassembly
#print axioms VPSP.P1CertifiedPhysicalAtlasTheorem.certifiedStaticAtlas_denominator_calibration_package
#print axioms VPSP.P1CertifiedPhysicalAtlasTheorem.constantBaseCoefficient_integral_pos_of_support
#print axioms VPSP.P1CertifiedPhysicalAtlasTheorem.constantBaseCoefficient_support_pos_of_live_set
#print axioms
  VPSP.P1CertifiedPhysicalAtlasTheorem.constantBaseCoefficient_live_set_subset_support_of_pos
#print axioms VPSP.P1CertifiedPhysicalAtlasTheorem.constantBaseCoefficient_support_pos_of_positive_live_set
#print axioms VPSP.P1CertifiedPhysicalAtlasTheorem.constantBaseCoefficient_integral_pos_of_live_set
#print axioms VPSP.P1CertifiedPhysicalAtlasTheorem.constantBaseCoefficient_integral_pos_of_positive_live_set
#print axioms VPSP.P1CertifiedPhysicalAtlasTheorem.certifiedStaticAtlas_denominator_calibration_package_of_constant_support
#print axioms
  VPSP.P1CertifiedPhysicalAtlasTheorem.certifiedStaticAtlas_denominator_calibration_package_of_constant_live_set
#print axioms
  VPSP.P1CertifiedPhysicalAtlasTheorem.certifiedStaticAtlas_denominator_calibration_package_of_constant_positive_live_set
#print axioms
  VPSP.P1CertifiedPhysicalAtlasTheorem.certifiedStaticAtlas_evidence_eventually_half_of_constant_reassembly
#print axioms
  VPSP.P1CertifiedPhysicalAtlasTheorem.certifiedStaticAtlas_evidence_eventually_half_of_constant_support
#print axioms
  VPSP.P1CertifiedPhysicalAtlasTheorem.certifiedStaticAtlas_evidence_eventually_half_of_constant_live_set
#print axioms
  VPSP.P1CertifiedPhysicalAtlasTheorem.certifiedStaticAtlas_evidence_eventually_half_of_constant_positive_live_set
#print axioms
  VPSP.P1CertifiedPhysicalAtlasTheorem.certifiedStaticAtlas_normalizedObservable_error_bound_eventually_of_constant_support
#print axioms
  VPSP.P1CertifiedPhysicalAtlasTheorem.certifiedStaticAtlas_normalizedObservable_error_bound_eventually_of_constant_live_set
#print axioms
  VPSP.P1CertifiedPhysicalAtlasTheorem.certifiedStaticAtlas_normalizedObservable_error_bound_eventually_of_constant_positive_live_set
#print axioms
  VPSP.P1CertifiedPhysicalAtlasTheorem.certifiedStaticAtlas_normalizedObservable_tendsto_of_constant_support_error_bounds
#print axioms
  VPSP.P1CertifiedPhysicalAtlasTheorem.certifiedStaticAtlas_normalizedObservable_tendsto_of_constant_live_set_error_bounds
#print axioms
  VPSP.P1CertifiedPhysicalAtlasTheorem.certifiedStaticAtlas_normalizedObservable_tendsto_of_constant_positive_live_set_error_bounds
#print axioms VPSP.P1CertifiedPhysicalAtlasTheorem.certifiedStaticAtlas_posteriorLaw_package
#print axioms VPSP.P1CertifiedPhysicalAtlasTheorem.certifiedStaticAtlas_posteriorLaw_package_of_constant_reassembly
#print axioms VPSP.P1CertifiedPhysicalAtlasTheorem.certifiedStaticAtlas_posteriorLaw_package_of_constant_support
#print axioms
  VPSP.P1CertifiedPhysicalAtlasTheorem.certifiedStaticAtlas_posteriorLaw_package_of_constant_live_set
#print axioms
  VPSP.P1CertifiedPhysicalAtlasTheorem.certifiedStaticAtlas_posteriorLaw_package_of_constant_positive_live_set
#print axioms VPSP.P1CertifiedPhysicalAtlasTheorem.certifiedPhysicalAtlas_tail_and_complement_package
