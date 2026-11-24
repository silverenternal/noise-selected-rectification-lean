# N1 finite-index tail versus compact physical head obstruction (2026-09-27)

## Formal artifact

`N1CompactHeadFiniteTailObstruction20260927.lean` proves
`finite_tail_does_not_supply_compact_physical_head`.

## Statement actually checked

The physical points are `escapingPoint n = (n : ℝ)` and the scalar masses are
the summable geometric sequence

\[
  m_n = (1/2)\,2^{-n}.
\]

The module proves all three facts simultaneously:

1. `Summable geometricMass`;
2. every finite index head has compact physical image, and for every
   `δ > 0` some finite head has complement mass below `δ`;
3. the full physical range `Set.range escapingPoint` is not compact, because
   it is unbounded.

The tail statement is obtained from the standard finite-complement tsum
convergence theorem.  Compactness of each finite image is obtained from
finiteness, while the noncompactness proof uses a compact-set closed-ball
bound and `exists_nat_gt`.

## Boundary and interpretation

This is an abstract minimal obstruction, not a counterexample to the literal
NSR-S selector.  It proves only that intrinsic/countable finite-index tail
control cannot by itself construct a compact physical head or a physical
tightness statement.  A genuine N1 compact-head theorem must add a geometric
localization, inner-regularity, or equivalent physical containment hypothesis.
It does not address the already proved conditional compact-core bridge under
`HasClosedGridIntrinsicGqBudget`.

## Verification

- `lake env lean Research/NoiseSelectedRectification/N1CompactHeadFiniteTailObstruction20260927.lean`: passed.
- Printed theorem axioms: only `propext`, `Classical.choice`, and `Quot.sound`.
- No `sorry`, custom axiom, physical selector, coarea identity, or posterior
  conclusion is used.
