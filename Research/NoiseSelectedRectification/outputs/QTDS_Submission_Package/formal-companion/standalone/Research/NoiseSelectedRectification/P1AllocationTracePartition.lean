import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Base normal-trace partitions

A variable-codimension tube allocation needs more than a chartwise normal
trace. Its traces have to reassemble the base fibre coefficient exactly.
This module formalizes that measure-theoretic reassembly: a countable Borel,
nonnegative trace partition with pointwise total one preserves every
integrable fibre observable.
-/

namespace VPSP.P1AllocationTracePartition

open Filter MeasureTheory
open scoped BigOperators

noncomputable section

/-- A concrete a.e. base-point partition supplied by the normal traces of a
physical tube allocation. `traceHasSumOne` is stronger than merely writing a
pointwise `tsum = 1`: it makes the interchange with integrals available and
prevents a hidden non-summable signed family. -/
structure BaseTracePartition {S : Type*} [MeasurableSpace S]
    (mu : Measure S) where
  trace : ℕ → S → ℝ
  trace_measurable : ∀ i, Measurable (trace i)
  trace_nonneg : ∀ᵐ s ∂mu, ∀ i, 0 ≤ trace i s
  traceHasSumOne : ∀ᵐ s ∂mu, HasSum (fun i => trace i s) 1

namespace BaseTracePartition

variable {S : Type*} [MeasurableSpace S] {mu : Measure S}

/-- Every member of a nonnegative trace partition lies in `[0,1]` almost
everywhere. This is derived, rather than added as a redundant bound. -/
theorem trace_le_one_ae (partition : BaseTracePartition mu) (i : ℕ) :
    ∀ᵐ s ∂mu, trace partition i s ≤ 1 := by
  filter_upwards [partition.trace_nonneg, partition.traceHasSumOne] with s hnonneg hsum
  calc
    partition.trace i s ≤ ∑' j : ℕ, partition.trace j s :=
      hsum.summable.le_tsum i (fun j _ => hnonneg j)
    _ = 1 := hsum.tsum_eq

/-- Each trace-weighted integrable observable is integrable. -/
theorem integrable_trace_mul
    (partition : BaseTracePartition mu) (g : S → ℝ) (hg : Integrable g mu)
    (i : ℕ) :
    Integrable (fun s => partition.trace i s * g s) mu := by
  refine hg.norm.mono' ((partition.trace_measurable i).aestronglyMeasurable.mul
    hg.aestronglyMeasurable) ?_
  filter_upwards [partition.trace_nonneg, partition.trace_le_one_ae i] with s hnonneg hle
  rw [norm_mul, Real.norm_of_nonneg (hnonneg i)]
  exact mul_le_of_le_one_left (norm_nonneg (g s)) hle

/-- The trace-weighted functions sum pointwise to the original observable on
the a.e. base partition. -/
theorem trace_mul_hasSum_ae
    (partition : BaseTracePartition mu) (g : S → ℝ) :
    ∀ᵐ s ∂mu, HasSum (fun i => partition.trace i s * g s) (g s) := by
  filter_upwards [partition.traceHasSumOne] with s hsum
  simpa using hsum.mul_right (g s)

/-- The nonnegative domination family used to exchange the trace sum and the
integral has exactly the norm of `g` as its pointwise sum. -/
theorem trace_norm_hasSum_ae
    (partition : BaseTracePartition mu) (g : S → ℝ) :
    ∀ᵐ s ∂mu, HasSum (fun i => partition.trace i s * ‖g s‖) ‖g s‖ := by
  filter_upwards [partition.traceHasSumOne] with s hsum
  simpa using hsum.mul_right ‖g s‖

/-- A trace partition reassembles every integrable fibre observable. This is
exactly the coefficient identity needed after local normal-tube limits: it
rules out both duplicated and missing leading `pi/J` mass from overlapping
base chart domains. -/
theorem hasSum_integral_trace_mul_eq_integral
    (partition : BaseTracePartition mu) (g : S → ℝ) (hg : Integrable g mu) :
    HasSum (fun i => ∫ s, partition.trace i s * g s ∂mu) (∫ s, g s ∂mu) := by
  apply MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun i s => partition.trace i s * ‖g s‖)
  · intro i
    exact ((partition.trace_measurable i).aestronglyMeasurable.mul hg.aestronglyMeasurable)
  · intro i
    filter_upwards [partition.trace_nonneg] with s hnonneg
    rw [norm_mul, Real.norm_of_nonneg (hnonneg i)]
  · filter_upwards [partition.trace_norm_hasSum_ae g] with s hsum
    exact hsum.summable
  · refine hg.norm.congr ?_
    filter_upwards [partition.trace_norm_hasSum_ae g] with s hsum
    exact hsum.tsum_eq.symm
  · exact partition.trace_mul_hasSum_ae g

/-- The usable `tsum` form of the preceding exact base-coefficient
reassembly. -/
theorem tsum_integral_trace_mul_eq_integral
    (partition : BaseTracePartition mu) (g : S → ℝ) (hg : Integrable g mu) :
    (∑' i : ℕ, ∫ s, partition.trace i s * g s ∂mu) = ∫ s, g s ∂mu :=
  (hasSum_integral_trace_mul_eq_integral partition g hg).tsum_eq

end BaseTracePartition

end

end VPSP.P1AllocationTracePartition

#print axioms VPSP.P1AllocationTracePartition.BaseTracePartition.trace_le_one_ae
#print axioms VPSP.P1AllocationTracePartition.BaseTracePartition.integrable_trace_mul
#print axioms VPSP.P1AllocationTracePartition.BaseTracePartition.hasSum_integral_trace_mul_eq_integral
#print axioms VPSP.P1AllocationTracePartition.BaseTracePartition.tsum_integral_trace_mul_eq_integral
