import Research.NoiseSelectedRectification.G4GraphClosureStationaryLimit20260918

namespace VPSP.G4AsymptoticDissipationGraph20260919

open Filter Topology

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If an exact quadratic dissipation identity has energy derivative tending to
zero along a convergent family, continuity of the operator transports the
asymptotic zero-dissipation conclusion to the limiting state.  The identity
and energy convergence are explicit hypotheses; this is independent of any
NSR-S/PDE identification. -/
theorem stationary_limit_of_asymptotic_dissipation
    (A : E →L[ℝ] E) {ι : Type*} {l : Filter ι} [NeBot l]
    (uι : ι → E) (E' : ι → ℝ) {u : E}
    (hu : Tendsto uι l (𝓝 u))
    (hidentity : ∀ i, E' i = -2 * ‖A (uι i)‖ ^ 2)
    (henergy : Tendsto E' l (𝓝 0)) :
    A u = 0 := by
  have hsq : Tendsto (fun i => ‖A (uι i)‖ ^ 2) l (𝓝 0) := by
    have hscaled : Tendsto (fun i => -(E' i) / 2) l (𝓝 0) := by
      simpa using (henergy.neg.div_const 2)
    apply hscaled.congr'
    filter_upwards [] with i
    rw [hidentity i]
    ring
  have hnorm : Tendsto (fun i => ‖A (uι i)‖) l (𝓝 0) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [] with i
      exact lt_of_lt_of_le ha (norm_nonneg _)
    · intro b hb
      have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
      have hsquare : ∀ᶠ i in l, ‖A (uι i)‖ ^ 2 < b ^ 2 :=
        (tendsto_order.mp hsq).2 (b ^ 2) hb2
      filter_upwards [hsquare] with i hi
      have hn : 0 ≤ ‖A (uι i)‖ := norm_nonneg _
      nlinarith
  have hAto : Tendsto (fun i => A (uι i)) l (𝓝 (0 : E)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa using hnorm
  have hgraph := VPSP.G4GraphClosureStationaryLimit.graph_closed_of_continuous A hu hAto
  exact hgraph.symm

#print axioms stationary_limit_of_asymptotic_dissipation

end VPSP.G4AsymptoticDissipationGraph20260919
