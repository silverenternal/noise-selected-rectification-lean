# R7 critical actual-tail decay evidence

**Status:** kernel-checked standalone atom; registered in
`scripts/NSRTrustedBoundary.lean` (import at line 89, three declarations in the
required-name list at lines 1268–1270). Its existence closes only the
**actual-tail** half of the interface in
`R7_NORMALIZER_TRUNCATED_MELLIN_GAP_CONVERGENCE_BLOCKER_20260916.md`; the
moving head deficit, normalizer–Mellin gap, second-order constant, and any
probability / TV / matrix / publication claim remain open.

`R7CriticalTailDecayAtom.lean` strengthens the previous fixed-root bound
`tailActual(T) <= 4` at literal critical roots `T >= 1` to

\[
0\le \operatorname{tailActual}(T)
\le \frac4T,
\qquad
\operatorname{tailActual}(T)=
\int_{(T,\infty)}w_{1/2}(t)D_L(t)\,dt.
\]

The proof combines the earlier exponential cutoff bound with the already
checked Mellin inequality `w_(1/2)(t) <= 1/t`, and then uses `t >= T`.
It also proves that for every selected nonnegative literal critical root
sequence at natural cutoffs,

\[
\operatorname{tailActual}(T_n)\longrightarrow0.
\]

This closes only the **actual-tail** half of the interface in
`R7_NORMALIZER_TRUNCATED_MELLIN_GAP_CONVERGENCE_BLOCKER_20260916.md`.
It does not prove convergence of the moving head deficit, convergence of the
normalizer--Mellin gap, identify a second-order constant, or make any
probability, TV, matrix, or publication claim.

The same module now also proves the sharper one-sided decomposition bound
`K(L,1/2) - M_T <= 4/T` at every literal critical root with `T >= 1`, and
therefore the eventual selected-root estimate `K(n,1/2)-M_{T_n} <= 2/n`.
This gives the available `limsup <= 0` half of the gap along natural-root
sequences; the nonnegative moving head deficit is still not shown to vanish,
so no two-sided limit or full asymptotic constant is promoted.

Validation from repository root:

```sh
lake env lean Research/NoiseSelectedRectification/R7CriticalTailDecayAtom.lean
```

The module prints ordinary Lean logical axioms only (`propext`,
`Classical.choice`, `Quot.sound`); it has no `sorryAx` dependency.
