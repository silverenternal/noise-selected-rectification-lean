# Kernel-stability proof-search blueprint

The G2 live-normal-Gram continuity interface currently assumes equality of
kernels at different points. Constant derivative rank alone does not supply
that equality. Test this exact missing implication on the C-infinity map
`f : R × R → R`, `f(x,y) = x + y²`: the derivatives at `(0,0)` and `(-1,1)`
are respectively `(u,v) ↦ u` and `(u,v) ↦ u + 2v`. Both are surjective (thus
have equal rank), but their kernels differ because `(0,1)` belongs only to
the first kernel. Both base points lie on the same zero fibre.

Use local library search (`rg`, `exact?`, `fun_prop`) to discover derivative
and surjectivity/rank lemmas, then retain explicit checked proofs. This is a
counterexample to inferring kernel equality from constant rank, not an
obstruction to a legitimate varying-kernel normal trivialization or to
normal-Gram continuity. It does not retire the general G2 target.

Before promotion: focused Lean check and `#print axioms` for all exported
results. Save source responses and search output; no external proof oracle.
