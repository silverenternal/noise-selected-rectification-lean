# R7 critical-root to h/g cutoff bridge — blueprint (2026-09-24)

## Target

For a raw scalar cutoff `T` satisfying

\[
\operatorname{scalarLogTailPhase}(1,L,1/2,T)=0,
\]

and `0 ≤ T`, prove

\[
g(\log(1+T))=2L,qquad g(u)=e^u-1-u.
\]

Then restate it for a named escape scale `A` under the explicit identity
`A = log(1 + T)`.

## Exact route

1. Use `scalarLogTailPhase_critical_root_iff_manuscriptCutoff` to obtain
   `T - log(1+T) = 2L`.
2. Use `0 ≤ T` to establish `0 < 1+T`, so `exp_log` is applicable.
3. Expand `criticalEscapeG` and close by linear arithmetic.

## Boundary

This atom is conditional on the supplied scalar root and nonnegativity. It
constructs no root and does not identify a manuscript index, density,
reference measure, sign marginal, integral, limit, Scheffé, or TV statement.
