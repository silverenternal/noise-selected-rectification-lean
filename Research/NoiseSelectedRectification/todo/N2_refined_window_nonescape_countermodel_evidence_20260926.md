# N2 refined-window nonescape countermodel (2026-09-26)

`N2RefinedWindowNonescapeCountermodel20260926.lean` isolates the implication
needed after shrinking canonical sources to inverse-agreement windows. Its
ambient space is `ℕ × ℝ`, its zero fibre is `ℕ × {0}`, and residual magnitude
is `|y|`. The old source at index `n` is `{n} × (-1,1)`; the refined source is
`{n} × (-1/(n+1), 1/(n+1))`.

Lean proves the old sources cover the fixed level-1 strip. Every refined
source is open, contains its own zero-fibre base, lies in the corresponding
old source, and the refined union covers the entire zero fibre. Yet for every
positive level, `exists_nearLevel_point_in_oldSource_outside_refined` supplies
a point below that residual level inside an old source and outside all
refined sources. Consequently no positive strip lies in the refined union.

This formal countermodel shows that old nonescape plus pointwise open base
windows and zero-fibre coverage cannot by themselves yield refined-window
nonescape. It is an abstract topological model, not an NSR-S skeleton; a
stronger theorem using extra structure of the actual Euclidean inverse or
pointwise near-level-centred charts is still possible but unproved.

Verification: `lake env lean
Research/NoiseSelectedRectification/N2RefinedWindowNonescapeCountermodel20260926.lean`
from the repository root exited 0. `#print axioms` reports only `propext`,
`Classical.choice`, and `Quot.sound` for the no-positive-level theorem.
