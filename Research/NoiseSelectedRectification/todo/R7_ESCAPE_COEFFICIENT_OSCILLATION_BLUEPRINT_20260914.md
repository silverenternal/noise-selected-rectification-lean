# R7 escape coefficient oscillation blueprint (2026-09-14)

Status: **active source-resistant boundary atom for R7 Proposition 6.**
This is a sharpness/falsification target for the one-sided tail-limit
assumption in `log_tail_logpower_asymmetric_coefficient_extension.tex`.  It
does not assert novelty, a necessary-and-sufficient criterion, or a general
noncompact-fibre result.

## Exact target

Fix `eta <= 1`, and write `H=H_eta`.  Construct a fixed Borel coefficient
`c:R -> [1,2]`, with `c(x)=1` for `x<0`, for which the positive-side tail
has no limit and the normalized sign law under the R7 likelihood has no
limit as `epsilon -> 0`.  Hence the positive one-sided limit in Proposition
6 cannot simply be deleted while retaining its universal escaped sign-law
conclusion.

The construction is to use an increasing sequence

```text
2 = R_0 < R_1 < ... ,     R_n/R_(n+1) -> 0,
```

and a Borel block multiplier `a:[0,infinity)->{1,2}` equal to `1` and `2`
on alternating intervals `[R_n,R_(n+1))`.  Set, for `x>=0`,

```text
c(x)=a(H(x^2)),
```

and set `c(x)=1` for `x<0`.  At cutoff mass `M_L=H(T_L)`, the positive
branch has leading mass

```text
A(M_L) = integral_0^(M_L) a(u)^(-1) du,
```

while the negative branch has leading mass `M_L`.

## Finite proof DAG

| atom | obligation | falsification check |
| --- | --- | --- |
| O1 | Choose `R_(n+1)=R_n^2` after a harmless initial adjustment; show the terminal block dominates all prior mass. | Verify `R_n/R_(n+1)->0`. |
| O2 | Pull `c` back through the increasing coordinate `H(x^2)`; prove Borelness, `1<=c<=2`, and failure of the positive tail limit. | The two alternating unbounded blocks force subsequences with values 1 and 2. |
| O3 | Use the existing log-power transition estimate uniformly for coefficient values in `[1,2]` to replace each branch integral by its cutoff cumulative mass up to `o(M_L)`. | This must not assume convergence of `c`. |
| O4 | Along cutoff masses at alternating block endpoints, show `A(M_L)/M_L -> 1` or `1/2`; derive positive sign limits `1/2` and `1/3`. | Distinct subsequential sign limits rule out weak and TV convergence. |

## Paper and decision linkage

This atom validates the boundary paragraph immediately after Proposition 6
in `manuscript/r2_beta_phase/log_tail_logpower_asymmetric_coefficient_extension.tex`.
Its same-day artifact is a conventional proof record with explicit
subsequences.  The closest checked context is the scalar slow-variation
material in `R7_LOGPOWER_ASYMMETRIC_PRIMARY_COMPARATOR_20260914.md`; the
counterexample does not claim to originate that mechanism.  Decision date:
2026-09-14.  Retire the atom if the uniform cutoff replacement in O3 cannot
be derived without a tail-limit hypothesis.
