# R7 escape sign Cesaro criterion blueprint (2026-09-14)

Status: **active exact-family R7 strengthening.** This task follows the
oscillation counterexample and targets only the posterior sign marginal in
the escape phases `eta <= 1`. It does not target a joint escaped TV law,
arbitrary two-sided coefficients, general slow variation, novelty, or
submission readiness.

## Statement target

Fix `eta <= 1`. On the negative branch take `c=1`; on the positive branch
let

```text
c(sqrt(t)) = a(H_eta(t)),     0<c0<=a<=c1,
A(M)=integral_0^M a(u)^(-1) du.
```

Prove the exact asymptotic sign formula

```text
P_epsilon(X>0) - A(M_L)/(A(M_L)+M_L) -> 0,
M_L=H_eta(T_L).
```

Since `M_L` continuously traverses all sufficiently large values, the sign
marginal converges if and only if the reciprocal Cesaro mean `A(M)/M`
converges. If its limit is `q`, the sign limit is `q/(1+q)`.

## Finite proof DAG

| atom | obligation | failure boundary |
| --- | --- | --- |
| C1 | Establish a uniform cutoff replacement for any measurable `a` in `[c0,c1]`. | It must use only positive bounds, never a tail limit. |
| C2 | Apply `u=H_eta(t)` to identify the positive leading branch mass as `A(M_L)` and the negative one as `M_L`. | Keep signed `1/2` factors until they cancel in the sign ratio. |
| C3 | Prove the displayed sign approximation and its iff consequence. | This is for the sign marginal; it does not imply a joint-TV limit. |
| C4 | Recover the alternating-block example as a failed-Cesaro regression test. | Its `1/2` and `1/3` subsequences must agree with C3. |

## Linkage

This names the R7 manuscript's newly integrated oscillation boundary as its
predecessor and would add a sharp positive companion only after independent
audit. The nearest prior context is Drasin's classical scalar
slow-variation/Tauberian work recorded in
`R7_LOGPOWER_ASYMMETRIC_PRIMARY_COMPARATOR_20260914.md`; this exact
probabilistic sign criterion makes no claim to originate Cesaro or
slow-variation methods. Decision date: 2026-09-14. Retire if C1 cannot be
made uniform without a pointwise tail limit.
