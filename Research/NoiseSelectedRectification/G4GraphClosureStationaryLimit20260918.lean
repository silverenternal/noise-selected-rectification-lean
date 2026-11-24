import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# G4 operator graph closure and stationary-limit atom

This file isolates the closure step needed after an analytic dissipation
identity has been established.  A continuous (hence everywhere-defined)
operator has a closed graph: if states converge and their operator values
converge, the limiting value is the operator applied to the limiting state.
A stationary sequence version then transports exact zero dissipation through
this graph closure.  No PDE/source identification is asserted here.
-/

namespace VPSP.G4GraphClosureStationaryLimit

open Filter Topology

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Closed-graph identity for a continuous linear operator, expressed with
filters so that it applies to arbitrary convergent nets/sequences. -/
theorem graph_closed_of_continuous
    (A : E →L[ℝ] E) {u y : E} {ι : Type*} {l : Filter ι} [NeBot l]
    {uι : ι → E}
    (hu : Tendsto uι l (𝓝 u))
    (hAu : Tendsto (fun i => A (uι i)) l (𝓝 y)) :
    y = A u := by
  have hAcont : Tendsto (fun i => A (uι i)) l (𝓝 (A u)) :=
    (A.continuous.tendsto u).comp hu
  exact tendsto_nhds_unique hAu hAcont

/-- If every member of a convergent state family is stationary for the same
operator dissipation identity, the limit state is stationary as well.  The
energy derivative and identity are retained explicitly, so this theorem does
not manufacture the analytic identity. -/
theorem stationary_limit_of_exact_dissipation
    (A : E →L[ℝ] E) {ι : Type*} {l : Filter ι} [NeBot l]
    (uι : ι → E) (E' : ι → ℝ)
    {u : E}
    (hu : Tendsto uι l (𝓝 u))
    (hidentity : ∀ i, E' i = -2 * ‖A (uι i)‖ ^ 2)
    (hstationary : ∀ i, E' i = 0) :
    A u = 0 := by
  have hAzero : ∀ i, A (uι i) = 0 := by
    intro i
    have hnormsq : ‖A (uι i)‖ ^ 2 = 0 := by
      nlinarith [hidentity i, hstationary i]
    have hnorm : ‖A (uι i)‖ = 0 := by
      nlinarith [sq_nonneg ‖A (uι i)‖]
    exact norm_eq_zero.mp hnorm
  have hAto : Tendsto (fun i => A (uι i)) l (𝓝 (0 : E)) := by
    simpa only [hAzero] using (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : E)) l (𝓝 0))
  have hgraph := graph_closed_of_continuous A hu hAto
  exact hgraph.symm

#print axioms graph_closed_of_continuous
#print axioms stationary_limit_of_exact_dissipation

end VPSP.G4GraphClosureStationaryLimit
