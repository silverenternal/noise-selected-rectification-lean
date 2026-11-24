import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Measure.Map

/-!
# Representative-safe tangent domains for Gaussian regular flows

These lemmas isolate two analytic facts needed by the rectification/Hodge
bridge.  They do not assume the desired rectification derivative.

* a measure-preserving composition operator on `L^p` is independent of the
  pointwise representative of an almost-everywhere flow;
* on the classical continuous core, convergence of measure-preserving maps to
  the identity implies strong convergence of every induced `L^p` composition
  operator, for finite `p`.

The extension from continuous maps to Ambrosio--Figalli regular Lagrangian
flows is deliberately not claimed here.
-/

namespace VPSP.RegularFlowTangentDomain

open Filter MeasureTheory Topology
open scoped ENNReal

section RepresentativeIndependence

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
variable {μ : Measure α} {p : ℝ≥0∞}

/-- `L^p` observables cannot distinguish two measure-preserving flow maps that
agree almost everywhere.  This is the exact quotient-level statement needed
before a regular Lagrangian flow may enter a tangent construction. -/
theorem lpComposition_independent_of_ae_representative
    (u : Lp E p μ) {f g : α → α}
    (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ)
    (hfg : f =ᵐ[μ] g) :
    Lp.compMeasurePreserving f hf u = Lp.compMeasurePreserving g hg u := by
  apply Subtype.ext
  exact AEEqFun.compMeasurePreserving_congr u.1 hf hg.measurable hfg

/-- The transported law itself is independent of an almost-everywhere choice
of flow representative. -/
theorem pushforward_independent_of_ae_representative
    {f g : α → α} (_hf : AEMeasurable f μ) (_hg : AEMeasurable g μ)
    (hfg : f =ᵐ[μ] g) :
    Measure.map f μ = Measure.map g μ :=
  Measure.map_congr hfg

/-- The graph coupling `(Id,T)_# μ`, which is the actual input law seen by
rectification, is independent of the almost-everywhere representative of
`T`. -/
theorem graphCoupling_independent_of_ae_representative
    {β : Type*} [MeasurableSpace β] {T S : α → β}
    (_hT : AEMeasurable (fun x => (x, T x)) μ)
    (_hS : AEMeasurable (fun x => (x, S x)) μ)
    (hTS : T =ᵐ[μ] S) :
    Measure.map (fun x => (x, T x)) μ =
      Measure.map (fun x => (x, S x)) μ := by
  apply Measure.map_congr
  filter_upwards [hTS] with x hx
  simp only [Prod.mk.injEq, true_and]
  exact hx

end RepresentativeIndependence

section ClassicalCore

variable {X E I : Type*}
variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [R1Space X]
variable [NormedAddCommGroup E]
variable {μ : Measure X} [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A noncircular classical-core bridge.  If a family of continuous maps is
measure preserving and converges to the identity as maps, its Koopman action
converges strongly on every finite `L^p` space. -/
theorem lpComposition_tendsto_identity_on_classical_core
    (u : Lp E p μ) {l : Filter I} {flow : I → C(X, X)}
    (hflow : Tendsto flow l (𝓝 (ContinuousMap.id X)))
    (hpres : ∀ i, MeasurePreserving (flow i) μ μ)
    (hp : p ≠ ∞) :
    Tendsto (fun i => Lp.compMeasurePreserving (flow i) (hpres i) u)
      l (𝓝 u) := by
  have hu : Tendsto (fun _ : I => u) l (𝓝 u) := tendsto_const_nhds
  have hcomp := hu.compMeasurePreservingLp hflow hpres (MeasurePreserving.id μ) hp
  have htarget :
      Lp.compMeasurePreserving (⇑(ContinuousMap.id X)) (MeasurePreserving.id μ) u = u := by
    exact Lp.compMeasurePreserving_id_apply u
  rw [htarget] at hcomp
  exact hcomp

end ClassicalCore

section Isometry

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
variable [NormedAddCommGroup E] {μ : Measure X} {p : ℝ≥0∞}

/-- Every time slice of a measure-preserving flow acts isometrically on
`L^p`.  This supplies the uniform bound used in the density argument for the
regular-flow extension. -/
theorem lpComposition_norm_eq
    (u : Lp E p μ) (f : C(X, X)) (hf : MeasurePreserving f μ μ) :
    ‖Lp.compMeasurePreserving f hf u‖ = ‖u‖ :=
  Lp.norm_compMeasurePreserving u hf

end Isometry

section RegularFlowSequentialCore

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
variable [OpensMeasurableSpace X]
variable [NormedAddCommGroup E] {μ : Measure X} [IsFiniteMeasure μ]
variable [SecondCountableTopologyEither X E]
variable {p : ℝ≥0∞}

/-- Sequential strong `L^p` continuity for an a.e. regular-flow germ acting on
a continuous `L^p` observable.  Unlike the classical-core result above, the
flow maps need only be measurable and measure preserving; pointwise
convergence is required only almost everywhere.  This is the exact analytic
form needed for polynomial vector fields along an Ambrosio--Figalli flow. -/
theorem eLpNorm_comp_tendsto_of_ae_flow_tendsto_id
    (u : X → E) (hu_cont : Continuous u) (hu : MemLp u p μ)
    {flow : ℕ → X → X}
    (hpres : ∀ n, MeasurePreserving (flow n) μ μ)
    (hflow : ∀ᵐ x ∂μ, Tendsto (fun n => flow n x) atTop (𝓝 x))
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    Tendsto (fun n => eLpNorm (u ∘ flow n - u) p μ) atTop (𝓝 0) := by
  have hmeas : ∀ n, AEStronglyMeasurable (u ∘ flow n) μ := fun n =>
    hu.aestronglyMeasurable.comp_quasiMeasurePreserving (hpres n).quasiMeasurePreserving
  have hconst : UniformIntegrable (fun _ : ℕ => u) p μ :=
    uniformIntegrable_const hp hp_top hu
  have hp_zero : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hui : UniformIntegrable (fun n => u ∘ flow n) p μ := by
    refine uniformIntegrable_of hp hp_top hmeas ?_
    intro ε hε
    obtain ⟨C, hC⟩ := hconst.spec hp_zero hp_top hε
    refine ⟨C, fun n => ?_⟩
    let tail : X → E := {x | C ≤ ‖u x‖₊}.indicator u
    have htail_meas : AEStronglyMeasurable tail μ := by
      dsimp [tail]
      exact hu_cont.aestronglyMeasurable.indicator
        (measurableSet_le measurable_const hu_cont.nnnorm.measurable)
    have hpoint :
        {x | C ≤ ‖(u ∘ flow n) x‖₊}.indicator (u ∘ flow n) = tail ∘ flow n := by
      funext x
      by_cases hx : C ≤ ‖u (flow n x)‖₊ <;> simp [tail, hx]
    rw [hpoint, eLpNorm_comp_measurePreserving htail_meas (hpres n)]
    exact hC 0
  refine tendsto_Lp_finite_of_tendsto_ae hp hp_top hmeas hu hui.unifIntegrable ?_
  filter_upwards [hflow] with x hx
  exact hu_cont.continuousAt.tendsto.comp hx

/-- Real-time right continuity follows from the sequential theorem because the
right-neighbourhood filter at zero is countably generated.  This closes the
topological upgrade needed before the Banach-valued Cesàro tangent lemma can
be applied to a regular-flow integral equation. -/
theorem eLpNorm_comp_tendsto_right_of_ae_flow_tendsto_id
    (u : X → E) (hu_cont : Continuous u) (hu : MemLp u p μ)
    {flow : ℝ → X → X}
    (hpres : ∀ t, MeasurePreserving (flow t) μ μ)
    (hflow : ∀ᵐ x ∂μ,
      Tendsto (fun t => flow t x) (𝓝[>] (0 : ℝ)) (𝓝 x))
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    Tendsto (fun t => eLpNorm (u ∘ flow t - u) p μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [tendsto_iff_seq_tendsto]
  intro times htimes
  have hflow_seq : ∀ᵐ x ∂μ,
      Tendsto (fun n => flow (times n) x) atTop (𝓝 x) := by
    filter_upwards [hflow] with x hx
    exact hx.comp htimes
  change Tendsto (fun n => eLpNorm (u ∘ flow (times n) - u) p μ)
    atTop (𝓝 0)
  exact eLpNorm_comp_tendsto_of_ae_flow_tendsto_id
    u hu_cont hu (fun n => hpres (times n)) hflow_seq hp hp_top

/-- Quotient-valued version of the real-time theorem.  It supplies the strong
`L^p` Koopman-orbit hypothesis used by `RegularFlowCesaroTangent` from the
primitive a.e. trajectory continuity and measure-preservation data. -/
theorem lp_comp_tendsto_right_of_ae_flow_tendsto_id
    [Fact (1 ≤ p)]
    (u : X → E) (hu_cont : Continuous u) (hu : MemLp u p μ)
    {flow : ℝ → X → X}
    (hpres : ∀ t, MeasurePreserving (flow t) μ μ)
    (hflow : ∀ᵐ x ∂μ,
      Tendsto (fun t => flow t x) (𝓝[>] (0 : ℝ)) (𝓝 x))
    (hp_top : p ≠ ∞) :
    Tendsto
      (fun t => Lp.compMeasurePreserving (flow t) (hpres t) (hu.toLp u))
      (𝓝[>] (0 : ℝ)) (𝓝 (hu.toLp u)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm
    (fun t => Lp.compMeasurePreserving (flow t) (hpres t) (hu.toLp u)) u hu).2
  have hraw := eLpNorm_comp_tendsto_right_of_ae_flow_tendsto_id
    u hu_cont hu hpres hflow Fact.out hp_top
  apply hraw.congr'
  filter_upwards with t
  have hcoe :
      (Lp.compMeasurePreserving (flow t) (hpres t) (hu.toLp u) : X → E) =ᵐ[μ]
        u ∘ flow t :=
    (Lp.coeFn_compMeasurePreserving (hu.toLp u) (hpres t)).trans
      ((hpres t).quasiMeasurePreserving.ae hu.coeFn_toLp)
  exact eLpNorm_congr_ae (hcoe.symm.sub EventuallyEq.rfl)

end RegularFlowSequentialCore

end VPSP.RegularFlowTangentDomain

#print axioms VPSP.RegularFlowTangentDomain.lpComposition_independent_of_ae_representative
#print axioms VPSP.RegularFlowTangentDomain.pushforward_independent_of_ae_representative
#print axioms VPSP.RegularFlowTangentDomain.graphCoupling_independent_of_ae_representative
#print axioms VPSP.RegularFlowTangentDomain.lpComposition_tendsto_identity_on_classical_core
#print axioms VPSP.RegularFlowTangentDomain.lpComposition_norm_eq
#print axioms VPSP.RegularFlowTangentDomain.eLpNorm_comp_tendsto_of_ae_flow_tendsto_id
#print axioms VPSP.RegularFlowTangentDomain.eLpNorm_comp_tendsto_right_of_ae_flow_tendsto_id
#print axioms VPSP.RegularFlowTangentDomain.lp_comp_tendsto_right_of_ae_flow_tendsto_id
