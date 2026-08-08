import Research.NoiseSelectedRectification.P1DisjointBaseCellTrace

/-!
# Exact normal traces for base-saturated tube allocations

The O2 law needs a normal trace for a physical tube allocation; a Borel
base partition alone is not enough.  This module proves the constructive
case in which a single injective tube chart is allocated by base ownership
and the allocation is saturated in its normal coordinate.  The pulled-back
indicator is then exactly constant along every normal ray, hence has its
required trace without an additional limiting hypothesis.

This is intentionally a one-chart lemma.  Images of different charts or
strata can still meet; their physical allocation and incidence estimate are
separate O2 obligations and are not hidden here.
-/

namespace VPSP.P1SaturatedTubeTrace

open Filter Topology MeasureTheory Set
open VPSP.P1DisjointBaseCellTrace

noncomputable section

variable {S V X : Type*}

/-- A base cell saturated in all normal coordinate directions. -/
def saturatedCoordinateCell (cell : ℕ → Set S) (i : ℕ) : Set (S × V) :=
  cell i ×ˢ Set.univ

/-- Its actual image under a chosen tube chart. -/
def saturatedTubeImage (chart : S × V → X) (cell : ℕ → Set S) (i : ℕ) : Set X :=
  chart '' saturatedCoordinateCell cell i

/-- The base trace intended by the saturated physical allocation. -/
def baseIndicatorTrace (cell : ℕ → Set S) (i : ℕ) : S → ℝ :=
  (cell i).indicator fun _ => 1

/-- In an injective normal chart, membership in the saturated physical image
is exactly base-cell membership.  This is the geometric content required
before an indicator can be called a normal trace. -/
theorem mem_saturatedTubeImage_iff
    (chart : S × V → X) (hinj : Function.Injective chart)
    (cell : ℕ → Set S) (i : ℕ) (s : S) (v : V) :
    chart (s, v) ∈ saturatedTubeImage chart cell i ↔ s ∈ cell i := by
  constructor
  · rintro ⟨u, hu, hchart⟩
    have husv : u = (s, v) := hinj hchart
    simpa [saturatedCoordinateCell, husv] using hu
  · intro hs
    refine ⟨(s, v), ?_, rfl⟩
    simpa [saturatedCoordinateCell] using hs

/-- The physical allocation indicator agrees pointwise with its base trace
after pullback through an injective tube chart. -/
theorem saturatedTubeImage_indicator_eq_baseIndicatorTrace
    (chart : S × V → X) (hinj : Function.Injective chart)
    (cell : ℕ → Set S) (i : ℕ) (s : S) (v : V) :
    (saturatedTubeImage chart cell i).indicator (fun _ : X => (1 : ℝ)) (chart (s, v)) =
      baseIndicatorTrace cell i s := by
  unfold baseIndicatorTrace
  by_cases hs : s ∈ cell i
  · rw [Set.indicator_of_mem ((mem_saturatedTubeImage_iff chart hinj cell i s v).mpr hs),
      Set.indicator_of_mem hs]
  · have hnot : chart (s, v) ∉ saturatedTubeImage chart cell i := fun hmem =>
      hs ((mem_saturatedTubeImage_iff chart hinj cell i s v).mp hmem)
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hs]

/-- If every positive-noise tube chart uses the same base-saturated
allocation and is injective, then its trace is exact along **any** normal
path. In particular the path may be the P1 rescaled normal coordinate
`epsilon ↦ epsilon * A(s)^+ w`; it is not restricted to a fixed vector. -/
theorem tendsto_saturatedTubeIndicator_to_baseTrace_along_normalPath
    (chart : ℝ → S × V → X) (hinj : ∀ epsilon, Function.Injective (chart epsilon))
    (cell : ℕ → Set S) (i : ℕ) (s : S) (normalPath : ℝ → V) :
    Tendsto
      (fun epsilon : ℝ =>
        (saturatedTubeImage (chart epsilon) cell i).indicator (fun _ : X => (1 : ℝ))
          (chart epsilon (s, normalPath epsilon)))
      (𝓝[>] (0 : ℝ)) (𝓝 (baseIndicatorTrace cell i s)) := by
  have hfun :
      (fun epsilon : ℝ =>
        (saturatedTubeImage (chart epsilon) cell i).indicator (fun _ : X => (1 : ℝ))
          (chart epsilon (s, normalPath epsilon))) =
        fun _ : ℝ => baseIndicatorTrace cell i s := by
    funext epsilon
    exact saturatedTubeImage_indicator_eq_baseIndicatorTrace
      (chart epsilon) (hinj epsilon) cell i s (normalPath epsilon)
  rw [hfun]
  exact tendsto_const_nhds

/-- Fixed normal coordinates are the special case of the pathwise trace
theorem; this compatibility lemma keeps the simpler API available. -/
theorem tendsto_saturatedTubeIndicator_to_baseTrace
    (chart : ℝ → S × V → X) (hinj : ∀ epsilon, Function.Injective (chart epsilon))
    (cell : ℕ → Set S) (i : ℕ) (s : S) (v : V) :
    Tendsto
      (fun epsilon : ℝ =>
        (saturatedTubeImage (chart epsilon) cell i).indicator (fun _ : X => (1 : ℝ))
          (chart epsilon (s, v)))
      (𝓝[>] (0 : ℝ)) (𝓝 (baseIndicatorTrace cell i s)) := by
  simpa using tendsto_saturatedTubeIndicator_to_baseTrace_along_normalPath
    chart hinj cell i s (fun _ : ℝ => v)

/-- The exact saturated-chart trace specializes directly to the concrete
base partition built from physically disjoint base cells. -/
theorem tendsto_saturatedTubeIndicator_to_coverTrace
    {S : Type*} [MeasurableSpace S] {mu : Measure S} {V X : Type*}
    (cover : DisjointBaseCellCover mu)
    (chart : ℝ → S × V → X) (hinj : ∀ epsilon, Function.Injective (chart epsilon))
    (i : ℕ) (s : S) (v : V) :
    Tendsto
      (fun epsilon : ℝ =>
        (saturatedTubeImage (chart epsilon) cover.cell i).indicator (fun _ : X => (1 : ℝ))
          (chart epsilon (s, v)))
      (𝓝[>] (0 : ℝ)) (𝓝 (cover.trace i s)) := by
  simpa [DisjointBaseCellCover.trace, baseIndicatorTrace] using
    tendsto_saturatedTubeIndicator_to_baseTrace chart hinj cover.cell i s v

end

end VPSP.P1SaturatedTubeTrace

#print axioms VPSP.P1SaturatedTubeTrace.mem_saturatedTubeImage_iff
#print axioms VPSP.P1SaturatedTubeTrace.saturatedTubeImage_indicator_eq_baseIndicatorTrace
#print axioms VPSP.P1SaturatedTubeTrace.tendsto_saturatedTubeIndicator_to_baseTrace_along_normalPath
#print axioms VPSP.P1SaturatedTubeTrace.tendsto_saturatedTubeIndicator_to_baseTrace
#print axioms VPSP.P1SaturatedTubeTrace.tendsto_saturatedTubeIndicator_to_coverTrace
