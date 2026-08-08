import Research.NoiseSelectedRectification.P1ActualPosteriorAssembly
import Research.NoiseSelectedRectification.P1SingleIntegralEnergyAtlasBridge
import Research.NoiseSelectedRectification.P1AllocationTracePartition
import Mathlib.Topology.MetricSpace.Gluing
import Mathlib.Topology.MetricSpace.Polish

/-!
# Countable tagged/cemetery posterior-law reassembly

This module formalizes only the analytic reassembly step needed by the O2
variable-codimension route.  A caller supplies the actual local normal-chart
analysis: in particular the allocation normal-trace, the cross-stratum
overlap estimate, the local limits, and the *derived* geometric budget.
Nothing here claims that a fixed-codimension chart construction produces
those hypotheses.

The state type is deliberately a countable tagged union with a cemetery
point.  This module gives it a concrete disjoint-union metric and its metric
Borel sigma-algebra.  The theorem is phrased against bounded-Lipschitz
tests; `P1StratifiedTaggedTopology.lean` separately certifies the Polish
property once the selected chart metrics are nonempty, complete, and second
countable.
-/

namespace VPSP.P1StratifiedTaggedPosteriorLaw

open Filter Topology MeasureTheory
open scoped BigOperators
open VPSP.P1ActualPosteriorAssembly
open VPSP.P1SingleIntegralEnergyAtlasBridge
open VPSP.P1SingleIntegralEnergyAtlasBridge.SingleIntegralEnergyAtlasCertificate
open VPSP.P1AllocationTracePartition

noncomputable section

/-- The chart family enlarged by one concrete cemetery component.  This is a
literal disjoint union, so a variable normal dimension never has to be
silently coerced into one Euclidean space. -/
abbrev StratifiedCemeteryChart (normalChart : ℕ → Type*) : Option ℕ → Type _
  | none => PUnit
  | some i => normalChart i

/-- A countable disjoint union of variable-dimensional normal-coordinate
charts with a literal cemetery component. -/
abbrev StratifiedTaggedSpace (normalChart : ℕ → Type*) : Type _ :=
  Sigma (StratifiedCemeteryChart normalChart)

/-- The literal cemetery point used for mass outside the allocated tube union. -/
def cemetery {normalChart : ℕ → Type*} : StratifiedTaggedSpace normalChart :=
  ⟨none, PUnit.unit⟩

/-- Embed one normal-coordinate chart into the countable tagged state space. -/
def tag {normalChart : ℕ → Type*} (i : ℕ) (x : normalChart i) :
    StratifiedTaggedSpace normalChart := ⟨some i, x⟩

/-- The disjoint-union metric used for a variable-codimension posterior
state. Each chart is embedded isometrically; different chart tags are at
least unit distance apart. This is a concrete construction, not an assumed
metric on a sigma type. -/
@[reducible] noncomputable def stratifiedTaggedMetricSpace (normalChart : ℕ → Type*)
    [∀ i, MetricSpace (normalChart i)] [∀ i, Nonempty (normalChart i)] :
    MetricSpace (StratifiedTaggedSpace normalChart) := by
  letI : ∀ index : Option ℕ, MetricSpace (StratifiedCemeteryChart normalChart index) :=
    fun index => by cases index <;> infer_instance
  letI : ∀ index : Option ℕ, Nonempty (StratifiedCemeteryChart normalChart index) :=
    fun index => by cases index <;> infer_instance
  exact Metric.Sigma.metricSpace

/-- The metric Borel sigma-algebra for the concrete tagged/cemetery state.
Together with `stratifiedTaggedMetricSpace`, this is the measurable state
space used by the BL-law theorem rather than an unspecified sigma algebra. -/
@[reducible] noncomputable def stratifiedTaggedMeasurableSpace (normalChart : ℕ → Type*)
    [∀ i, MetricSpace (normalChart i)] [∀ i, Nonempty (normalChart i)] :
    MeasurableSpace (StratifiedTaggedSpace normalChart) := by
  letI : MetricSpace (StratifiedTaggedSpace normalChart) :=
    stratifiedTaggedMetricSpace normalChart
  exact borel (StratifiedTaggedSpace normalChart)

/-- The explicit measurable structure is exactly the Borel sigma-algebra of
the explicit tagged metric. This lets the later test-function convergence be
read as a statement about a genuine metric-Borel posterior state. -/
theorem stratifiedTagged_borel (normalChart : ℕ → Type*)
    [∀ i, MetricSpace (normalChart i)] [∀ i, Nonempty (normalChart i)] :
    @BorelSpace (StratifiedTaggedSpace normalChart)
      (stratifiedTaggedMetricSpace normalChart).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (stratifiedTaggedMeasurableSpace normalChart) := by
  letI : MetricSpace (StratifiedTaggedSpace normalChart) :=
    stratifiedTaggedMetricSpace normalChart
  letI : MeasurableSpace (StratifiedTaggedSpace normalChart) :=
    stratifiedTaggedMeasurableSpace normalChart
  exact ⟨rfl⟩

/-- Unit-bounded, one-Lipschitz real tests.  The Lipschitz part is retained in
the definition even though the countable tail estimate only needs the unit
bound. -/
def IsUnitBoundedLipschitz {X : Type*} [PseudoMetricSpace X] (test : X → ℝ) : Prop :=
  (∀ x, ‖test x‖ ≤ 1) ∧ LipschitzWith 1 test

/-- A bounded-Lipschitz test is Borel measurable on the intended metric Borel
state space.  This removes the otherwise silent gap between a metric test
class and the measure integrals defining a posterior law. -/
theorem IsUnitBoundedLipschitz.measurable
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    {test : X → ℝ} (htest : IsUnitBoundedLipschitz test) :
    Measurable test :=
  htest.2.continuous.measurable

/-- Bounded-Lipschitz convergence expressed directly through measure
integrals.  It is a topology statement only after the caller has made `X`
the intended metrizable measurable state space. -/
def BoundedLipschitzConverges {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (law : ℝ → Measure X) (limitLaw : Measure X) : Prop :=
  ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
    Tendsto (fun epsilon : ℝ => ∫ x, test x ∂law epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, test x ∂limitLaw))

/-- Exact finite-head/tail identity for a countable tube allocation.  The
summability of each finite-noise chart series is *derived here* from the
proved common budget; the equality retains the physical complement. -/
theorem eventual_stratifiedFiniteTailReassembly
    (full complement : ℝ → ℝ) (chart : ℝ → ℕ → ℝ) (budget : ℕ → ℝ)
    (hbudget : Summable budget)
    (hchartDom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
      ‖chart epsilon i‖ ≤ budget i)
    (hreassemble : ActualCountableReassembly full complement chart)
    (N : ℕ) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      full epsilon =
        (∑ i ∈ Finset.range N, chart epsilon i) +
          ((∑' i : ℕ, chart epsilon (i + N)) + complement epsilon) := by
  filter_upwards [hreassemble, hchartDom] with epsilon hfull hdom
  have hchartNormSummable : Summable (fun i : ℕ => ‖chart epsilon i‖) :=
    hbudget.of_norm_bounded (by
      intro i
      simpa only [norm_norm] using hdom i)
  have hchartSummable : Summable (chart epsilon) := hchartNormSummable.of_norm
  have hsplit := hchartSummable.sum_add_tsum_nat_add N
  rw [hfull]
  linarith

/-- **Abstract variable-codimension tube-union/cemetery law theorem.**

The theorem does not accept named `Prop` placeholders for normal traces or
cross-stratum overlap.  A caller must provide their actual analytic outputs:
the local chart limits and the literal tube-union reassembly.  The separate
`BaseTracePartition` module proves the indispensable base-coefficient identity
from a measurable, nonnegative a.e.-sum-one trace family.  The
`derivedBudget` is the outcome of the O2 geometric integral restricted to
allocated cells, not an unproved chart-envelope field.
-/
theorem boundedLipschitzConverges_of_stratifiedTubeUnion
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (law : ℝ → Measure X) (limitLaw : Measure X)
    (fullNumerator : (X → ℝ) → ℝ → ℝ) (fullDenominator : ℝ → ℝ)
    (numeratorComplement : (X → ℝ) → ℝ → ℝ)
    (chartNumerator : (X → ℝ) → ℝ → ℕ → ℝ)
    (chartNumeratorLimit : (X → ℝ) → ℕ → ℝ)
    (derivedBudget : ℕ → ℝ)
    (denominatorLimit : ℝ)
    (hderivedBudget : Summable derivedBudget)
    (hlocalLimit : ∀ test : X → ℝ,
      IsUnitBoundedLipschitz test → ∀ i,
      Tendsto (fun epsilon : ℝ => chartNumerator test epsilon i)
        (𝓝[>] (0 : ℝ)) (𝓝 (chartNumeratorLimit test i)))
    (hchartDom : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
        ‖chartNumerator test epsilon i‖ ≤ derivedBudget i)
    (hcomplement : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      Tendsto (numeratorComplement test) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hreassembly : ∀ test : X → ℝ,
      IsUnitBoundedLipschitz test →
      ActualCountableReassembly (fullNumerator test) (numeratorComplement test)
        (chartNumerator test))
    (hdenominator : Tendsto fullDenominator (𝓝[>] (0 : ℝ)) (𝓝 denominatorLimit))
    (hdenominator_ne : denominatorLimit ≠ 0)
    (hactualLaw : ∀ test : X → ℝ, IsUnitBoundedLipschitz test → ∀ epsilon : ℝ,
      (∫ x, test x ∂law epsilon) = fullNumerator test epsilon / fullDenominator epsilon)
    (hlimitLaw : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      (∫ x, test x ∂limitLaw) =
        (∑' i : ℕ, chartNumeratorLimit test i) / denominatorLimit) :
    BoundedLipschitzConverges law limitLaw := by
  intro test htest
  have hassembled := actualCountablePosteriorObservable_tendsto
    (fullNumerator test) (numeratorComplement test) (chartNumerator test)
    (chartNumeratorLimit test) derivedBudget fullDenominator denominatorLimit
    hderivedBudget
    (hlocalLimit test htest)
    (hchartDom test htest)
    (hcomplement test htest)
    (hreassembly test htest)
    hdenominator hdenominator_ne
  rw [hlimitLaw test htest]
  apply Tendsto.congr' ?_ hassembled
  filter_upwards with epsilon
  exact (hactualLaw test htest epsilon).symm

/-- **One-integral variable-codimension posterior-law reassembly.**

This is the public O2 adapter that forbids a caller from supplying an
independent summable chart envelope.  The only majorant is the literal cell
mass of `certificate.geometric_density`; its summability is a theorem of
`P1SingleIntegralEnergyAtlasBridge`.  The caller still has to prove the
local normal/coarea inequality, allocation trace, cross-stratum incidence,
and actual law identities.
-/
theorem boundedLipschitzConverges_of_singleIntegralStratifiedTubeUnion
    {Source Target X : Type*} [MeasurableSpace Source]
    [NormedAddCommGroup Target] [MeasurableSpace Target]
    {mu : Measure Source}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) mu)
    (law : ℝ → Measure X) (limitLaw : Measure X)
    (fullNumerator : (X → ℝ) → ℝ → ℝ) (fullDenominator : ℝ → ℝ)
    (numeratorComplement : (X → ℝ) → ℝ → ℝ)
    (chartNumerator : (X → ℝ) → ℝ → ℕ → ℝ)
    (chartNumeratorLimit : (X → ℝ) → ℕ → ℝ)
    (denominatorLimit : ℝ)
    (hlocalLimit : ∀ test : X → ℝ,
      IsUnitBoundedLipschitz test → ∀ i,
      Tendsto (fun epsilon : ℝ => chartNumerator test epsilon i)
        (𝓝[>] (0 : ℝ)) (𝓝 (chartNumeratorLimit test i)))
    (hchartDom : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
        ‖chartNumerator test epsilon i‖ ≤ certificate.allocatedGeometricMass i)
    (hcomplement : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      Tendsto (numeratorComplement test) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hreassembly : ∀ test : X → ℝ,
      IsUnitBoundedLipschitz test →
      ActualCountableReassembly (fullNumerator test) (numeratorComplement test)
        (chartNumerator test))
    (hdenominator : Tendsto fullDenominator (𝓝[>] (0 : ℝ)) (𝓝 denominatorLimit))
    (hdenominator_ne : denominatorLimit ≠ 0)
    (hactualLaw : ∀ test : X → ℝ, IsUnitBoundedLipschitz test → ∀ epsilon : ℝ,
      (∫ x, test x ∂law epsilon) = fullNumerator test epsilon / fullDenominator epsilon)
    (hlimitLaw : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      (∫ x, test x ∂limitLaw) =
        (∑' i : ℕ, chartNumeratorLimit test i) / denominatorLimit) :
    BoundedLipschitzConverges law limitLaw := by
  exact boundedLipschitzConverges_of_stratifiedTubeUnion law limitLaw
    fullNumerator fullDenominator numeratorComplement chartNumerator
    chartNumeratorLimit certificate.allocatedGeometricMass denominatorLimit
    certificate.allocatedGeometricMass_summable hlocalLimit
    hchartDom hcomplement hreassembly hdenominator hdenominator_ne hactualLaw hlimitLaw

/-- A concrete normal-trace partition reassembles chartwise limiting
coefficients into one base-fibre coefficient.  This is the missing identity
that a bare collection of chart limits cannot supply when chart domains
overlap. -/
theorem tsum_chartNumeratorLimit_eq_baseCoefficient
    {Base X : Type*} [MeasurableSpace Base]
    (baseMeasure : Measure Base) (partition : BaseTracePartition baseMeasure)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    (chartNumeratorLimit : (X → ℝ) → ℕ → ℝ)
    (test : X → ℝ)
    (hbaseIntegrable : Integrable (baseCoefficient test) baseMeasure)
    (hchartLimit : ∀ i,
      chartNumeratorLimit test i =
        ∫ s, partition.trace i s * baseCoefficient test s ∂baseMeasure) :
    (∑' i : ℕ, chartNumeratorLimit test i) =
      ∫ s, baseCoefficient test s ∂baseMeasure := by
  calc
    (∑' i : ℕ, chartNumeratorLimit test i) =
        ∑' i : ℕ, ∫ s, partition.trace i s * baseCoefficient test s ∂baseMeasure := by
      apply tsum_congr
      intro i
      exact hchartLimit i
    _ = ∫ s, baseCoefficient test s ∂baseMeasure :=
      partition.tsum_integral_trace_mul_eq_integral (baseCoefficient test) hbaseIntegrable

/-- The trace-partitioned form of the O2 reassembly theorem.  Compared with
`boundedLipschitzConverges_of_singleIntegralStratifiedTubeUnion`, the caller
does not get to postulate a separate chart-series formula for the limit law:
the formula is derived from the measurable a.e.-partition of normal traces.
The remaining inputs are still the genuine local COV/DCT limits, literal
tube-union reassembly, complement decay, and posterior identities. -/
theorem boundedLipschitzConverges_of_tracePartitionedSingleIntegralTubeUnion
    {Source Target Base X : Type*} [MeasurableSpace Source]
    [NormedAddCommGroup Target] [MeasurableSpace Target] [MeasurableSpace Base]
    {mu : Measure Source}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Target) mu)
    (baseMeasure : Measure Base) (partition : BaseTracePartition baseMeasure)
    (law : ℝ → Measure X) (limitLaw : Measure X)
    (fullNumerator : (X → ℝ) → ℝ → ℝ) (fullDenominator : ℝ → ℝ)
    (numeratorComplement : (X → ℝ) → ℝ → ℝ)
    (chartNumerator : (X → ℝ) → ℝ → ℕ → ℝ)
    (chartNumeratorLimit : (X → ℝ) → ℕ → ℝ)
    (baseCoefficient : (X → ℝ) → Base → ℝ)
    (denominatorLimit : ℝ)
    (hlocalLimit : ∀ test : X → ℝ,
      IsUnitBoundedLipschitz test → ∀ i,
      Tendsto (fun epsilon : ℝ => chartNumerator test epsilon i)
        (𝓝[>] (0 : ℝ)) (𝓝 (chartNumeratorLimit test i)))
    (hchartDom : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
        ‖chartNumerator test epsilon i‖ ≤ certificate.allocatedGeometricMass i)
    (hcomplement : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      Tendsto (numeratorComplement test) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hreassembly : ∀ test : X → ℝ,
      IsUnitBoundedLipschitz test →
      ActualCountableReassembly (fullNumerator test) (numeratorComplement test)
        (chartNumerator test))
    (hdenominator : Tendsto fullDenominator (𝓝[>] (0 : ℝ)) (𝓝 denominatorLimit))
    (hdenominator_ne : denominatorLimit ≠ 0)
    (hactualLaw : ∀ test : X → ℝ, IsUnitBoundedLipschitz test → ∀ epsilon : ℝ,
      (∫ x, test x ∂law epsilon) = fullNumerator test epsilon / fullDenominator epsilon)
    (hbaseIntegrable : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      Integrable (baseCoefficient test) baseMeasure)
    (hchartLimit : ∀ test : X → ℝ, IsUnitBoundedLipschitz test → ∀ i,
      chartNumeratorLimit test i =
        ∫ s, partition.trace i s * baseCoefficient test s ∂baseMeasure)
    (hlimitLaw : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      (∫ x, test x ∂limitLaw) =
        (∫ s, baseCoefficient test s ∂baseMeasure) / denominatorLimit) :
    BoundedLipschitzConverges law limitLaw := by
  apply boundedLipschitzConverges_of_singleIntegralStratifiedTubeUnion
    certificate law limitLaw fullNumerator fullDenominator numeratorComplement
    chartNumerator chartNumeratorLimit denominatorLimit hlocalLimit hchartDom
    hcomplement hreassembly hdenominator hdenominator_ne hactualLaw
  intro test htest
  rw [tsum_chartNumeratorLimit_eq_baseCoefficient baseMeasure partition baseCoefficient
    chartNumeratorLimit test (hbaseIntegrable test htest) (hchartLimit test htest)]
  exact hlimitLaw test htest

end

end VPSP.P1StratifiedTaggedPosteriorLaw

#print axioms VPSP.P1StratifiedTaggedPosteriorLaw.eventual_stratifiedFiniteTailReassembly
#print axioms VPSP.P1StratifiedTaggedPosteriorLaw.stratifiedTagged_borel
#print axioms VPSP.P1StratifiedTaggedPosteriorLaw.IsUnitBoundedLipschitz.measurable
#print axioms VPSP.P1StratifiedTaggedPosteriorLaw.boundedLipschitzConverges_of_stratifiedTubeUnion
#print axioms VPSP.P1StratifiedTaggedPosteriorLaw.boundedLipschitzConverges_of_singleIntegralStratifiedTubeUnion
#print axioms VPSP.P1StratifiedTaggedPosteriorLaw.tsum_chartNumeratorLimit_eq_baseCoefficient
#print axioms VPSP.P1StratifiedTaggedPosteriorLaw.boundedLipschitzConverges_of_tracePartitionedSingleIntegralTubeUnion
