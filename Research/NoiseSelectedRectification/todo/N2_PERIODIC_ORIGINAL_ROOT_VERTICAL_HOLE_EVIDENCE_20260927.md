# Original canonical root vertical hole — atomic evidence (2026-09-27)

**Blueprint.** The literal canonical source union is a union of least-grid
balls built from the actual `Classical.choose` strict-IFT charts. In the
isolated-root window the sheet branch is absent. At a point directly above
integer root `n`, no other root's ball can reach the point. Thus if the
height increment `t` reaches the actual least-grid radius at `n`, that point
is outside the entire original canonical region.

**Lean artifact.** `N2PeriodicOriginalRootVerticalHole20260927.lean` proves
`vertical_root_hole_of_radius_le` for `0 < t < 1/4` and
`isolatedOriginalGridRadius n ≤ t`. It also proves
`vertical_root_holes_of_unbounded_grid_indices`: if the actual isolated
least-grid indices are unbounded, then for every `N ≥ 4` there is an explicit
hole at `pairToPlane (n, 1 + 1/(N+1))`. These are original-allocation points,
not points in the replacement atlas.

The file additionally computes the **true periodic residual** at these
points: `pairToPlane (0, t(1+t))`, with Euclidean norm exactly `t(1+t)` for
`t ≥ 0`. Consequently
`unbounded_grid_indices_give_vertical_nonescape_witnesses` produces, for
every `ε > 0`, a vertical point outside the original canonical region whose
actual residual norm is below `ε`. This is a constructive conditional
counterexample to `hnonescape`, not just a contrapositive of the abstract
criterion.

**Dependency and failure gate.** Uses the independently established
root-window sheet exclusion and other-root separation in
`N1PeriodicCanonicalRootWindowSourceSeparation20260927.lean`. The new
theorem does not prove the least-grid indices are unbounded; nor does it
prove or disprove original `hnonescape`. It supplies a concrete geometric
falsification target if an index-divergent sequence is found.

**Check.** From repository root:
`lake env lean Research/NoiseSelectedRectification/N2PeriodicOriginalRootVerticalHole20260927.lean`
passed. Both `#print axioms` results contain only `propext`,
`Classical.choice`, and `Quot.sound`. The module is registered in
`lakefile.lean` and `scripts/NSRTrustedBoundary.lean`; the aggregate replay
and trusted-boundary check subsequently passed.
