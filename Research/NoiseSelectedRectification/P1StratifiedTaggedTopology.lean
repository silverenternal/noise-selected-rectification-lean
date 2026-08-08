import Research.NoiseSelectedRectification.P1StratifiedTaggedPosteriorLaw

/-!
# Concrete topology for the stratified tagged/cemetery state

The preceding law module defines the tagged/cemetery state as a sigma type
and chooses `Metric.Sigma.metricSpace`.  This companion proves the facts
needed to use that target as a metric-Borel posterior state: chart tags are
isometric embeddings, the cemetery is an isometric one-point component, and
the selected metric becomes Polish under explicit completeness and
second-countability hypotheses on *the selected chart metrics*.

No normal-trace, tube-overlap, coarea, or posterior assertion is made here.
-/

namespace VPSP.P1StratifiedTaggedTopology

open MeasureTheory Topology
open VPSP.P1StratifiedTaggedPosteriorLaw

noncomputable section

@[reducible] private def taggedMetricFamily (normalChart : ℕ → Type*)
    [∀ i, MetricSpace (normalChart i)] :
    ∀ index : Option ℕ, MetricSpace (StratifiedCemeteryChart normalChart index) := fun index => by
  cases index <;> infer_instance

private abbrev taggedNonemptyFamily (normalChart : ℕ → Type*)
    [∀ i, Nonempty (normalChart i)] :
    ∀ index : Option ℕ, Nonempty (StratifiedCemeteryChart normalChart index) := fun index => by
  cases index <;> infer_instance

/-- Every individual normal chart is an isometric component of the selected
tagged metric. -/
theorem tag_isometry (normalChart : ℕ → Type*)
    [∀ i, MetricSpace (normalChart i)] [∀ i, Nonempty (normalChart i)] (i : ℕ) :
    letI : MetricSpace (StratifiedTaggedSpace normalChart) :=
      stratifiedTaggedMetricSpace normalChart
    Isometry (fun x : normalChart i => tag (normalChart := normalChart) i x) := by
  letI : ∀ index : Option ℕ, MetricSpace (StratifiedCemeteryChart normalChart index) :=
    taggedMetricFamily normalChart
  letI : ∀ index : Option ℕ, Nonempty (StratifiedCemeteryChart normalChart index) :=
    taggedNonemptyFamily normalChart
  letI : MetricSpace (StratifiedTaggedSpace normalChart) :=
    stratifiedTaggedMetricSpace normalChart
  change Isometry (Sigma.mk (β := StratifiedCemeteryChart normalChart) (some i))
  exact Metric.Sigma.isometry_mk (some i)

/-- With Borel structures taken from the input chart metrics and from the
selected tagged metric, each chart injection is measurable.  This is the
interface used when a concrete allocated normal-coordinate map is assembled
into the total cemetery-valued map of the BL-law theorem. -/
theorem tag_measurable (normalChart : ℕ → Type*)
    [∀ i, MetricSpace (normalChart i)] [∀ i, Nonempty (normalChart i)]
    (i : ℕ) :
    letI : ∀ j, MeasurableSpace (normalChart j) := fun j => borel (normalChart j)
    letI : ∀ j, BorelSpace (normalChart j) := fun _ => ⟨rfl⟩
    letI : MetricSpace (StratifiedTaggedSpace normalChart) :=
      stratifiedTaggedMetricSpace normalChart
    letI : MeasurableSpace (StratifiedTaggedSpace normalChart) :=
      stratifiedTaggedMeasurableSpace normalChart
    letI : BorelSpace (StratifiedTaggedSpace normalChart) :=
      stratifiedTagged_borel normalChart
    Measurable (fun x : normalChart i => tag (normalChart := normalChart) i x) := by
  letI : ∀ j, MeasurableSpace (normalChart j) := fun j => borel (normalChart j)
  letI : ∀ j, BorelSpace (normalChart j) := fun _ => ⟨rfl⟩
  letI : MetricSpace (StratifiedTaggedSpace normalChart) :=
    stratifiedTaggedMetricSpace normalChart
  letI : MeasurableSpace (StratifiedTaggedSpace normalChart) :=
    stratifiedTaggedMeasurableSpace normalChart
  letI : BorelSpace (StratifiedTaggedSpace normalChart) :=
    stratifiedTagged_borel normalChart
  exact (tag_isometry normalChart i).continuous.measurable

/-- If the chosen metric on every nonempty normal chart is complete and has a
countable topology, then the *chosen* countable tagged/cemetery metric is a
Polish space.  These are genuine hypotheses on the metrics used in the
normal-coordinate law; an abstract `PolishSpace` on a chart with a different
compatible metric would not by itself justify this conclusion. -/
theorem stratifiedTagged_polishSpace (normalChart : ℕ → Type*)
    [∀ i, MetricSpace (normalChart i)] [∀ i, Nonempty (normalChart i)]
    [∀ i, CompleteSpace (normalChart i)] [∀ i, SecondCountableTopology (normalChart i)] :
    letI : MetricSpace (StratifiedTaggedSpace normalChart) :=
      stratifiedTaggedMetricSpace normalChart
    PolishSpace (StratifiedTaggedSpace normalChart) := by
  letI : ∀ index : Option ℕ, MetricSpace (StratifiedCemeteryChart normalChart index) :=
    taggedMetricFamily normalChart
  letI : ∀ index : Option ℕ, Nonempty (StratifiedCemeteryChart normalChart index) :=
    taggedNonemptyFamily normalChart
  letI : ∀ index : Option ℕ, CompleteSpace (StratifiedCemeteryChart normalChart index) :=
    fun index => match index with
      | none => by infer_instance
      | some i => by
        change CompleteSpace (normalChart i)
        infer_instance
  letI : ∀ index : Option ℕ, SecondCountableTopology (StratifiedCemeteryChart normalChart index) :=
    fun index => match index with
      | none => by infer_instance
      | some i => by
        change SecondCountableTopology (normalChart i)
        infer_instance
  letI : MetricSpace (StratifiedTaggedSpace normalChart) :=
    stratifiedTaggedMetricSpace normalChart
  haveI : CompleteSpace (StratifiedTaggedSpace normalChart) := Metric.Sigma.completeSpace
  infer_instance

end

end VPSP.P1StratifiedTaggedTopology

#print axioms VPSP.P1StratifiedTaggedTopology.tag_isometry
#print axioms VPSP.P1StratifiedTaggedTopology.tag_measurable
#print axioms VPSP.P1StratifiedTaggedTopology.stratifiedTagged_polishSpace
