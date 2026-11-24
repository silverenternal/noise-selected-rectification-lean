import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Closed-graph asymptotic dissipation kernel atom (G4-1)

The preceding continuous-operator bridge only applies after a bounded operator
realization has been constructed.  This atom instead works with an arbitrary
closed graph.  It therefore isolates the exact analytic endpoint available
for an unbounded closed OU generator: graph membership of approximants, graph
closedness, state convergence, and a quadratic dissipation identity suffice
to put the limiting state in the zero-output graph fibre.
-/

namespace VPSP.G4ClosedGraphAsymptoticKernel20260921

open Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E]

/-- Closed graph membership persists under simultaneous convergence of its
input and output coordinates. -/
theorem mem_closedGraph_of_tendsto
    {ι : Type*} {l : Filter ι} [NeBot l] (G : Set (E × E))
    (hG : IsClosed G) (u v : ι → E) {u₀ v₀ : E}
    (hu : Tendsto u l (𝓝 u₀)) (hv : Tendsto v l (𝓝 v₀))
    (hgraph : ∀ᶠ i in l, (u i, v i) ∈ G) :
    (u₀, v₀) ∈ G := by
  exact hG.mem_of_tendsto (hu.prodMk_nhds hv) hgraph

/-- A quadratic dissipation identity drives the output coordinate to zero when
its energy derivative tends to zero.  The graph is left abstract so the
conclusion applies to a closed, possibly unbounded operator graph. -/
theorem mem_closedGraph_zero_of_asymptotic_dissipation
    {ι : Type*} {l : Filter ι} [NeBot l] (G : Set (E × E))
    (hG : IsClosed G) (u v : ι → E) (energyDeriv : ι → ℝ) {u₀ : E}
    (hu : Tendsto u l (𝓝 u₀))
    (hgraph : ∀ᶠ i in l, (u i, v i) ∈ G)
    (hidentity : ∀ i, energyDeriv i = -2 * ‖v i‖ ^ 2)
    (henergy : Tendsto energyDeriv l (𝓝 0)) :
    (u₀, 0) ∈ G := by
  have hsq : Tendsto (fun i => ‖v i‖ ^ 2) l (𝓝 0) := by
    have hscaled : Tendsto (fun i => -(energyDeriv i) / 2) l (𝓝 0) := by
      simpa using (henergy.neg.div_const 2)
    apply hscaled.congr'
    filter_upwards [] with i
    rw [hidentity i]
    ring
  have hnorm : Tendsto (fun i => ‖v i‖) l (𝓝 0) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [] with i
      exact lt_of_lt_of_le ha (norm_nonneg _)
    · intro b hb
      have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
      have hsquare : ∀ᶠ i in l, ‖v i‖ ^ 2 < b ^ 2 :=
        (tendsto_order.mp hsq).2 (b ^ 2) hb2
      filter_upwards [hsquare] with i hi
      have hn : 0 ≤ ‖v i‖ := norm_nonneg _
      nlinarith
  have hv : Tendsto v l (𝓝 (0 : E)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa using hnorm
  exact mem_closedGraph_of_tendsto G hG u v hu hv hgraph

/-- For a graph representing an operator, zero output is precisely the kernel
certificate.  No single-valuedness assumption is needed for this conclusion. -/
def GraphKernel (G : Set (E × E)) : Set E := {u | (u, 0) ∈ G}

theorem mem_GraphKernel_of_asymptotic_dissipation
    {ι : Type*} {l : Filter ι} [NeBot l] (G : Set (E × E))
    (hG : IsClosed G) (u v : ι → E) (energyDeriv : ι → ℝ) {u₀ : E}
    (hu : Tendsto u l (𝓝 u₀))
    (hgraph : ∀ᶠ i in l, (u i, v i) ∈ G)
    (hidentity : ∀ i, energyDeriv i = -2 * ‖v i‖ ^ 2)
    (henergy : Tendsto energyDeriv l (𝓝 0)) :
    u₀ ∈ GraphKernel G := by
  exact mem_closedGraph_zero_of_asymptotic_dissipation G hG u v energyDeriv
    hu hgraph hidentity henergy

end VPSP.G4ClosedGraphAsymptoticKernel20260921

#print axioms VPSP.G4ClosedGraphAsymptoticKernel20260921.mem_closedGraph_of_tendsto
#print axioms VPSP.G4ClosedGraphAsymptoticKernel20260921.mem_closedGraph_zero_of_asymptotic_dissipation
#print axioms VPSP.G4ClosedGraphAsymptoticKernel20260921.mem_GraphKernel_of_asymptotic_dissipation
