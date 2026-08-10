import Research.NoiseSelectedRectification.P1StratifiedTaggedPosteriorLaw
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Actual posterior laws for allocated variable-codimension tubes

`P1StratifiedTaggedPosteriorLaw` proves the analytic countable reassembly
once supplied with scalar chart numerators and an actual-law identity.  This
file removes a potentially serious gap at that interface.  It starts with a
literal nonnegative ambient density, normalizes it against its real evidence,
pushes that probability through one total measurable (tube-or-cemetery) map,
and derives the chart-series plus cemetery identity from measurable,
pairwise-disjoint physical allocation cells.

The module deliberately does **not** assert that an arbitrary clean fibre
provides these cells, their normal traces, or their local coarea limits.  The
general nonlinear construction of those geometric data remains the O2
obligation.  In particular, this is not a promotion of the mixed polynomial
witness to a general clean-fibre theorem.
-/

namespace VPSP.P1StratifiedActualPosteriorLaw

open Filter Topology MeasureTheory Set
open scoped BigOperators
open VPSP.P1AllocationTracePartition
open VPSP.P1SingleIntegralEnergyAtlasBridge
open VPSP.P1SingleIntegralEnergyAtlasBridge.SingleIntegralEnergyAtlasCertificate
open VPSP.P1StratifiedTaggedPosteriorLaw

noncomputable section

/-- The actual unnormalized posterior data at every positive or negative
parameter value for which a law is requested.  The small-noise analysis only
uses the restriction `epsilon -> 0+`, but keeping the density total makes the
finite-noise measure and its pushforward genuine Lean objects rather than
eventual quotient functionals. -/
structure NormalizedPosteriorKernel {Source : Type*} [MeasurableSpace Source]
    (baseMeasure : Measure Source) where
  density : ℝ → Source → ℝ
  density_measurable : ∀ epsilon, Measurable (density epsilon)
  density_nonneg : ∀ epsilon x, 0 ≤ density epsilon x
  density_integrable : ∀ epsilon, Integrable (density epsilon) baseMeasure
  evidence : ℝ → ℝ
  evidence_eq_integral : ∀ epsilon,
    evidence epsilon = ∫ x, density epsilon x ∂baseMeasure
  evidence_pos : ∀ epsilon, 0 < evidence epsilon

namespace NormalizedPosteriorKernel

variable {Source : Type*} [MeasurableSpace Source]
  {baseMeasure : Measure Source}

/-- The normalized ambient posterior measure associated with the literal
unnormalized density and its actual evidence. -/
def posteriorMeasure (kernel : NormalizedPosteriorKernel baseMeasure) (epsilon : ℝ) :
    Measure Source :=
  baseMeasure.withDensity (fun x => ENNReal.ofReal (kernel.density epsilon x / kernel.evidence epsilon))

theorem normalized_density_nonneg (kernel : NormalizedPosteriorKernel baseMeasure)
    (epsilon : ℝ) (x : Source) :
    0 ≤ kernel.density epsilon x / kernel.evidence epsilon :=
  div_nonneg (kernel.density_nonneg epsilon x) (kernel.evidence_pos epsilon).le

theorem integrable_normalized_density (kernel : NormalizedPosteriorKernel baseMeasure)
    (epsilon : ℝ) :
    Integrable (fun x => kernel.density epsilon x / kernel.evidence epsilon) baseMeasure :=
  (kernel.density_integrable epsilon).div_const _

theorem integral_normalized_density_eq_one (kernel : NormalizedPosteriorKernel baseMeasure)
    (epsilon : ℝ) :
    (∫ x, kernel.density epsilon x / kernel.evidence epsilon ∂baseMeasure) = 1 := by
  rw [MeasureTheory.integral_div, ← kernel.evidence_eq_integral]
  field_simp [ne_of_gt (kernel.evidence_pos epsilon)]

theorem posteriorMeasure_univ (kernel : NormalizedPosteriorKernel baseMeasure)
    (epsilon : ℝ) :
    kernel.posteriorMeasure epsilon Set.univ = 1 := by
  unfold posteriorMeasure
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (kernel.integrable_normalized_density epsilon)
      (Filter.Eventually.of_forall (kernel.normalized_density_nonneg epsilon)),
    kernel.integral_normalized_density_eq_one]
  norm_num

theorem posteriorMeasure_isProbability (kernel : NormalizedPosteriorKernel baseMeasure)
    (epsilon : ℝ) :
    IsProbabilityMeasure (kernel.posteriorMeasure epsilon) :=
  ⟨kernel.posteriorMeasure_univ epsilon⟩

end NormalizedPosteriorKernel

/-- A literal measurable allocation of a countable tube family and its real
cemetery complement.  The equality to the complement is intentionally a
field of sets, rather than an unexamined scalar `complementMass` assumption:
it is what lets the countable set-integral theorem derive reassembly. -/
structure PhysicalTubeAllocation (Source : Type*) [MeasurableSpace Source] where
  cell : ℝ → ℕ → Set Source
  cell_measurable : ∀ epsilon i, MeasurableSet (cell epsilon i)
  cell_pairwise_disjoint : ∀ epsilon, Pairwise (Function.onFun Disjoint (cell epsilon))
  cemetery : ℝ → Set Source
  cemetery_eq_compl_iUnion : ∀ epsilon, cemetery epsilon = (⋃ i, cell epsilon i)ᶜ

namespace PhysicalTubeAllocation

variable {Source : Type*} [MeasurableSpace Source]

theorem union_measurable (allocation : PhysicalTubeAllocation Source) (epsilon : ℝ) :
    MeasurableSet (⋃ i, allocation.cell epsilon i) :=
  MeasurableSet.iUnion fun i => allocation.cell_measurable epsilon i

theorem cemetery_measurable (allocation : PhysicalTubeAllocation Source) (epsilon : ℝ) :
    MeasurableSet (allocation.cemetery epsilon) := by
  rw [allocation.cemetery_eq_compl_iUnion epsilon]
  exact (allocation.union_measurable epsilon).compl

end PhysicalTubeAllocation

variable {Source X : Type*} [MeasurableSpace Source] {baseMeasure : Measure Source}
  [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]

/-- The actual finite-noise law: normalize the ambient density and push it
through the one total selected-tube/cemetery map. -/
def pushedPosteriorLaw (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X) (epsilon : ℝ) : Measure X :=
  Measure.map (transport epsilon) (kernel.posteriorMeasure epsilon)

omit [PseudoMetricSpace X] [BorelSpace X] in
theorem pushedPosteriorLaw_isProbability (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X) (htransport : ∀ epsilon, Measurable (transport epsilon))
    (epsilon : ℝ) :
    IsProbabilityMeasure (pushedPosteriorLaw kernel transport epsilon) := by
  unfold pushedPosteriorLaw
  letI : IsProbabilityMeasure (kernel.posteriorMeasure epsilon) :=
    kernel.posteriorMeasure_isProbability epsilon
  exact Measure.isProbabilityMeasure_map (htransport epsilon).aemeasurable

/-- The raw, unnormalized observable numerator of the total transported
posterior. -/
def fullTubeNumerator (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X) (test : X → ℝ) (epsilon : ℝ) : ℝ :=
  ∫ x, test (transport epsilon x) * kernel.density epsilon x ∂baseMeasure

/-- The literal contribution assigned to one physical allocated tube cell. -/
def allocatedTubeNumerator (allocation : PhysicalTubeAllocation Source)
    (kernel : NormalizedPosteriorKernel baseMeasure) (transport : ℝ → Source → X)
    (test : X → ℝ) (epsilon : ℝ) (i : ℕ) : ℝ :=
  ∫ x in allocation.cell epsilon i,
    test (transport epsilon x) * kernel.density epsilon x ∂baseMeasure

/-- The literal cemetery contribution, taken over the complement of the
allocated tube union in the physical source space. -/
def cemeteryTubeNumerator (allocation : PhysicalTubeAllocation Source)
    (kernel : NormalizedPosteriorKernel baseMeasure) (transport : ℝ → Source → X)
    (test : X → ℝ) (epsilon : ℝ) : ℝ :=
  ∫ x in allocation.cemetery epsilon,
    test (transport epsilon x) * kernel.density epsilon x ∂baseMeasure

theorem integrable_fullTubeObservable
    (kernel : NormalizedPosteriorKernel baseMeasure) (transport : ℝ → Source → X)
    (htransport : ∀ epsilon, Measurable (transport epsilon))
    (test : X → ℝ) (htest : IsUnitBoundedLipschitz test) (epsilon : ℝ) :
    Integrable (fun x => test (transport epsilon x) * kernel.density epsilon x) baseMeasure := by
  have hmeas : AEStronglyMeasurable
      (fun x => test (transport epsilon x) * kernel.density epsilon x) baseMeasure :=
    (((htest.measurable.comp (htransport epsilon)).aestronglyMeasurable).mul
      (kernel.density_integrable epsilon).aestronglyMeasurable)
  refine (kernel.density_integrable epsilon).mono' hmeas ?_
  filter_upwards with x
  rw [norm_mul, Real.norm_of_nonneg (kernel.density_nonneg epsilon x)]
  simpa [mul_comm] using
    (mul_le_of_le_one_right (kernel.density_nonneg epsilon x) (htest.1 (transport epsilon x)))

/-- The nonempty content of the total-posterior construction: every
bounded-Lipschitz observable of the pushed-forward law is exactly its true
ambient numerator divided by the true evidence.  This is derived from
`Measure.map` and `withDensity`, not accepted as a caller supplied law
identity. -/
theorem integral_test_pushedPosteriorLaw_eq_normalized_fullNumerator
    (kernel : NormalizedPosteriorKernel baseMeasure) (transport : ℝ → Source → X)
    (htransport : ∀ epsilon, Measurable (transport epsilon))
    (test : X → ℝ) (htest : IsUnitBoundedLipschitz test) (epsilon : ℝ) :
    (∫ z, test z ∂pushedPosteriorLaw kernel transport epsilon) =
      fullTubeNumerator kernel transport test epsilon / kernel.evidence epsilon := by
  rw [show (∫ z, test z ∂pushedPosteriorLaw kernel transport epsilon) =
      ∫ x, test (transport epsilon x) ∂kernel.posteriorMeasure epsilon by
        exact integral_map (htransport epsilon).aemeasurable htest.2.continuous.aestronglyMeasurable]
  have hdensity_meas : Measurable (fun x =>
      ENNReal.ofReal (kernel.density epsilon x / kernel.evidence epsilon)) :=
    ((kernel.density_measurable epsilon).div_const (kernel.evidence epsilon)).ennreal_ofReal
  have hdensity_finite : ∀ᵐ x : Source ∂baseMeasure,
      ENNReal.ofReal (kernel.density epsilon x / kernel.evidence epsilon) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  unfold NormalizedPosteriorKernel.posteriorMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hdensity_meas hdensity_finite]
  have htoReal : ∀ x : Source,
      (ENNReal.ofReal (kernel.density epsilon x / kernel.evidence epsilon)).toReal =
        kernel.density epsilon x / kernel.evidence epsilon := fun x =>
    ENNReal.toReal_ofReal (kernel.normalized_density_nonneg epsilon x)
  simp_rw [htoReal, smul_eq_mul]
  change (∫ x, (kernel.density epsilon x / kernel.evidence epsilon) *
      test (transport epsilon x) ∂baseMeasure) = _
  rw [show (∫ x, (kernel.density epsilon x / kernel.evidence epsilon) *
      test (transport epsilon x) ∂baseMeasure) =
      (∫ x, test (transport epsilon x) * kernel.density epsilon x ∂baseMeasure) /
        kernel.evidence epsilon by
      rw [← MeasureTheory.integral_div]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with x
      field_simp [ne_of_gt (kernel.evidence_pos epsilon)]
      ]
  rfl

/-- Measurable physical allocation cells derive the exact full numerator
reassembly.  No branch-wise envelope, proxy posterior, or unexplained
`ActualCountableReassembly` premise is accepted here. -/
theorem fullTubeNumerator_eq_tsum_allocated_add_cemetery
    (allocation : PhysicalTubeAllocation Source)
    (kernel : NormalizedPosteriorKernel baseMeasure) (transport : ℝ → Source → X)
    (htransport : ∀ epsilon, Measurable (transport epsilon))
    (test : X → ℝ) (htest : IsUnitBoundedLipschitz test) (epsilon : ℝ) :
    fullTubeNumerator kernel transport test epsilon =
      (∑' i, allocatedTubeNumerator allocation kernel transport test epsilon i) +
        cemeteryTubeNumerator allocation kernel transport test epsilon := by
  let f : Source → ℝ := fun x => test (transport epsilon x) * kernel.density epsilon x
  have hf : Integrable f baseMeasure :=
    integrable_fullTubeObservable kernel transport htransport test htest epsilon
  have hUnion : MeasurableSet (⋃ i, allocation.cell epsilon i) :=
    allocation.union_measurable epsilon
  have hsplit : (∫ x, f x ∂baseMeasure) =
      (∫ x in ⋃ i, allocation.cell epsilon i, f x ∂baseMeasure) +
        ∫ x in (⋃ i, allocation.cell epsilon i)ᶜ, f x ∂baseMeasure :=
    (integral_add_compl hUnion hf).symm
  have hiUnion : (∫ x in ⋃ i, allocation.cell epsilon i, f x ∂baseMeasure) =
      ∑' i, ∫ x in allocation.cell epsilon i, f x ∂baseMeasure :=
    integral_iUnion (allocation.cell_measurable epsilon)
      (allocation.cell_pairwise_disjoint epsilon) hf.integrableOn
  unfold fullTubeNumerator allocatedTubeNumerator cemeteryTubeNumerator
  change (∫ x, f x ∂baseMeasure) = _
  rw [hsplit, hiUnion, ← allocation.cemetery_eq_compl_iUnion epsilon]

/-- Transport-general actual variable-codimension posterior-law bridge.

Unlike the tagged specialization below, this theorem does not require a
transport to collapse the physical complement to a cemetery point.  Once the
same literal complement numerator is shown to vanish, it is therefore usable
with the ambient identity transport and cannot turn an ambient posterior-law
claim into a tagged proxy law. -/
theorem boundedLipschitzConverges_of_actualTracePartitionedTubeAllocation_without_cemeteryTransport
    {Target Base : Type*} [NormedAddCommGroup Target] [MeasurableSpace Target]
    [MeasurableSpace Base]
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) baseMeasure)
    (kernel : NormalizedPosteriorKernel baseMeasure)
    (allocation : PhysicalTubeAllocation Source)
    (transport : ℝ → Source → X) (htransport : ∀ epsilon, Measurable (transport epsilon))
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
    BoundedLipschitzConverges (fun epsilon => pushedPosteriorLaw kernel transport epsilon)
      limitLaw := by
  apply boundedLipschitzConverges_of_tracePartitionedSingleIntegralTubeUnion
    certificate baseMeasureForTrace partition
    (fun epsilon => pushedPosteriorLaw kernel transport epsilon) limitLaw
    (fun test epsilon => fullTubeNumerator kernel transport test epsilon)
    kernel.evidence
    (fun test epsilon => cemeteryTubeNumerator allocation kernel transport test epsilon)
    (fun test epsilon i => allocatedTubeNumerator allocation kernel transport test epsilon i)
    chartNumeratorLimit baseCoefficient denominatorLimit
  · exact hlocalLimit
  · exact hchartDom
  · exact hcemetery
  · intro test htest
    exact Filter.Eventually.of_forall fun epsilon =>
      fullTubeNumerator_eq_tsum_allocated_add_cemetery allocation kernel transport htransport
        test htest epsilon
  · exact hdenominator
  · exact hdenominator_ne
  · intro test htest epsilon
    exact integral_test_pushedPosteriorLaw_eq_normalized_fullNumerator
      kernel transport htransport test htest epsilon
  · exact hbaseIntegrable
  · exact hchartLimit
  · exact hlimitLaw

/-- **Tagged/cemetery specialization of the preceding general bridge.**

This is the public O2 theorem for the final analytic step.  Its finite-noise
laws are already defined as pushforwards of normalized ambient posterior
measures; its tube series and cemetery term are actual set integrals over a
measurable physical allocation.  The remaining premises are exactly the
ones geometry must prove: local COV/DCT limits, the one-integral derived
budget domination, literal cemetery decay, evidence calibration, and the
Borel base-trace formula for the limit law.  The supplied total transport is
also required to equal the declared cemetery point on the literal physical
complement. It neither assumes a summable
envelope nor treats the explicit mixed witness as a general theorem.
-/
theorem boundedLipschitzConverges_of_actualTracePartitionedTubeAllocation
    {Target Base : Type*} [NormedAddCommGroup Target] [MeasurableSpace Target]
    [MeasurableSpace Base]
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
    BoundedLipschitzConverges (fun epsilon => pushedPosteriorLaw kernel transport epsilon)
      limitLaw := by
  have _cemetery_semantics : ∀ epsilon x, x ∈ allocation.cemetery epsilon →
      transport epsilon x = cemeteryPoint := htransport_cemetery
  exact boundedLipschitzConverges_of_actualTracePartitionedTubeAllocation_without_cemeteryTransport
    certificate kernel allocation transport htransport baseMeasureForTrace partition limitLaw
    chartNumeratorLimit baseCoefficient denominatorLimit hlocalLimit hchartDom hcemetery
    hdenominator hdenominator_ne hbaseIntegrable hchartLimit hlimitLaw

end

end VPSP.P1StratifiedActualPosteriorLaw

#print axioms VPSP.P1StratifiedActualPosteriorLaw.NormalizedPosteriorKernel.posteriorMeasure_isProbability
#print axioms VPSP.P1StratifiedActualPosteriorLaw.integral_test_pushedPosteriorLaw_eq_normalized_fullNumerator
#print axioms VPSP.P1StratifiedActualPosteriorLaw.fullTubeNumerator_eq_tsum_allocated_add_cemetery
#print axioms VPSP.P1StratifiedActualPosteriorLaw.boundedLipschitzConverges_of_actualTracePartitionedTubeAllocation_without_cemeteryTransport
#print axioms VPSP.P1StratifiedActualPosteriorLaw.boundedLipschitzConverges_of_actualTracePartitionedTubeAllocation
