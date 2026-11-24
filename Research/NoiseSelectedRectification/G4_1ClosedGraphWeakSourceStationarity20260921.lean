import Research.NoiseSelectedRectification.G3_1BLVelocityWeakLimit20260921

/-!
# G4-1 closed-graph stationarity from a limiting weak source

This is the minimal operator closure endpoint following a G3 weak-source
limit.  A concrete theory must establish membership in the operator graph for
finite-noise states, convergence of the states in the graph topology, and
convergence of the represented weak source to zero.  Closedness then places
the limiting state in the domain and kills its operator value.
-/

namespace VPSP.G4_1ClosedGraphWeakSourceStationarity20260921

open Filter Set Topology

noncomputable section

/-- Graph of an operator with an explicit, possibly proper domain. -/
def operatorGraph {E F : Type*} (domain : Set E) (operator : domain → F) : Set (E × F) :=
  {p | ∃ hp : p.1 ∈ domain, operator ⟨p.1, hp⟩ = p.2}

/-- If a G3 limiting weak source is represented by operator values along a
convergent family, a closed operator graph yields domain membership and
stationarity of the limit.  No continuity or everywhere-defined extension of
the operator is assumed. -/
theorem stationary_of_closed_operatorGraph_and_weakSource_tendsto_zero
    {E F I : Type*} [TopologicalSpace E] [TopologicalSpace F] [Zero F]
    {l : Filter I} [NeBot l]
    (domain : Set E) (operator : domain → F)
    (hclosed : IsClosed (operatorGraph domain operator))
    (state : I → E) (weakSource : I → F) (u : E)
    (hstate : Tendsto state l (𝓝 u))
    (hsource : Tendsto weakSource l (𝓝 (0 : F)))
    (hdomain : ∀ i, state i ∈ domain)
    (hrepresentation : ∀ i, operator ⟨state i, hdomain i⟩ = weakSource i) :
    ∃ hu : u ∈ domain, operator ⟨u, hu⟩ = 0 := by
  have hpairs : Tendsto (fun i => (state i, weakSource i)) l (𝓝 (u, 0)) :=
    hstate.prodMk_nhds hsource
  have hmem : (u, 0) ∈ operatorGraph domain operator := by
    apply hclosed.mem_of_tendsto hpairs
    filter_upwards with i
    exact ⟨hdomain i, hrepresentation i⟩
  rcases hmem with ⟨hu, hzero⟩
  exact ⟨hu, hzero⟩

end
end VPSP.G4_1ClosedGraphWeakSourceStationarity20260921

#print axioms VPSP.G4_1ClosedGraphWeakSourceStationarity20260921.stationary_of_closed_operatorGraph_and_weakSource_tendsto_zero
