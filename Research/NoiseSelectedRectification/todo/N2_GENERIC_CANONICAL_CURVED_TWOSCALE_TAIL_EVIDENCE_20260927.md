# Same-allocation generic curved two-scale tail evidence

Implemented in `N2GenericCanonicalCurvedTwoScaleTail20260927.lean`.

- `canonical_sublevel_chart_commonFrameIncidence` uses source-preserving zero retraction to locate the projected point in the actual cell's own/earlier owner zero trace. Explicit same-index chart alignment and a chart Lipschitz ceiling place the original cell's closed residual sublevel in `disjointifyCover U n ∩ thickening ((L*κ+1)*t) (Z n)`.
- `exists_eventual_actualSelected_gaussian_tail_of_curved_twoScale` unions these inclusions only once over the original `nearLevelCanonicalAllocatedCell` tail. It applies the existing curved-chart common-frame incidence charge using chart pushforward domination, a normal rank-`q` ball bound, and tangent tightness. Its output is an arbitrarily small eventual likelihood tail divided by `ε^q` for the literal original allocation.
- Focused check: `lake env lean Research/NoiseSelectedRectification/N2GenericCanonicalCurvedTwoScaleTail20260927.lean` passed on 2026-09-27. Both `#print axioms` outputs contain only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`.

Scope: all four substantive interfaces remain explicit hypotheses. This proves no unconditional NSR-S theorem and uses no `G_q` implication.
