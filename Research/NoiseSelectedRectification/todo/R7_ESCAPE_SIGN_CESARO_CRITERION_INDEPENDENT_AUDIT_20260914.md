# Independent audit: R7 escape-sign Cesaro criterion (2026-09-14)

Status: **passed for the stated one-sided, sign-marginal criterion.** This
audit independently checks
`R7_ESCAPE_SIGN_CESARO_CRITERION_EVIDENCE_20260914.md` against the exact
log-power Gaussian setup.  It does not establish a joint escaped
total-variation law, a result for two varying sign branches, a general
slow-variation theorem, novelty, or submission readiness.

## Objects checked

For fixed `eta <= 1`, write

```text
w_eta(t) = 1/(sqrt(t(1+t)) [log(e+t)]^eta),
H_eta(T) = integral_0^T w_eta(t) dt,
S_L(t) = t - 2L - log(1+t) - 2 eta log(log(e+t)).
```

Let `T_L` be the large root of `S_L=0`, `M_L=H_eta(T_L)`, and let the
positive branch have `c(sqrt(t))=a(H_eta(t))`, where the Borel function `a`
satisfies `0<c0<=a<=c1<infinity`; the negative branch is one.  Put
`A(M)=integral_0^M a(u)^(-1) du`.

## Audit findings

| obligation | result | verification |
| --- | --- | --- |
| Uniform replacement | **pass** | For `0<=q<=1` and `d>=c0`, rationalization gives `0 <= d^(-1)-(d^2+q)^(-1/2) = q/[d sqrt(d^2+q)(d+sqrt(d^2+q))] <= q/(2c0^3)`. Also `q <= 4(1-(1+q)^(-1/2))` on `[0,1]`: the difference has value zero at zero, a single interior maximum, and positive value at one. Hence the inner discrepancy is at most `(2/c0^3) integral_0^(T_L) w_eta(1-D_L)`, where `D_L=(1+exp(S_L))^(-1/2)`. Above the cutoff the discrepancy is just the retained integrand and is at most `w_eta exp(-S_L/2)`. The detailed base cutoff audit proves these inner-loss and outer-tail integrals are `o(1)`, hence `o(M_L)`, for every fixed `eta<=1`. The constants use only `c0`, so the statement is uniform over every measurable `d` in `[c0,c1]`. |
| Cutoff-side inequalities | **pass** | Put `g(t)=t-log(1+t)-2 eta log(log(e+t))`. For `eta<=0`, `g'` is positive on `(0,infinity)`. For `0<eta<=1`, `g'(t)=t/(1+t)-2eta/((e+t)log(e+t))` is strictly increasing, starts negative, and becomes positive; thus `g` first decreases and then increases. Since `g(0)=0` and the large root satisfies `g(T_L)=2L>0`, `S_L<=0` on `[0,T_L]` and `S_L>=0` on `[T_L,infinity)` once `L` is in the asserted large-root regime. This justifies the split used above. |
| Cumulative substitution | **pass** | `H_eta` is absolutely continuous with derivative `w_eta>0`; therefore `u=H_eta(t)` gives `integral_0^(T_L) w_eta(t)/a(H_eta(t)) dt=A(M_L)`. Taking `d=1` gives the negative branch mass `M_L`. Thus `I_L^+=A(M_L)+o(M_L)` and `I_L^-=M_L+o(M_L)`. |
| Exact sign factors | **pass** | The signed `t=x^2` change assigns each sign the factor `1/2`, so `K_L^c=(I_L^++I_L^-)/2`. Dividing the positive contribution `I_L^+/2` by this normalizer gives exactly `P_epsilon(X>0)=I_L^+/(I_L^++I_L^-)`; no factor of two remains. Since `A(M)/M` lies in `[c1^(-1),c0^(-1)]`, the two `o(M_L)` errors yield the displayed sign approximation. |
| Coverage of all large cumulative masses | **pass** | On the increasing branch, `L=g(T)/2` is continuous, strictly increasing, and unbounded. `H_eta` is continuous, strictly increasing, and unbounded precisely for `eta<=1`. Consequently `T -> H_eta(T)` followed by its inverse parametrizes every `M` above a fixed threshold by a unique sufficiently large `L`. The phrase that `M_L` traverses all sufficiently large values is therefore exact, rather than merely a subsequence statement. |
| Iff direction | **pass** | If `A(M)/M -> q`, the sign approximation gives the limit `q/(1+q)`. Conversely, a convergent sign marginal and the same approximation force `r_L=A(M_L)/M_L` to converge because `r -> r/(1+r)` is a homeomorphism on `[c1^(-1),c0^(-1)]`. The preceding full-range parametrization then forces `A(M)/M` to have the same limit over all large `M`. A Bernoulli sign marginal is determined by its positive probability, so this proves the claimed equivalence. |
| Alternating-block regression | **pass** | The oscillation construction has reciprocal Cesaro subsequential limits `1` and `1/2`. The audited formula gives `1/(1+1)=1/2` and `(1/2)/(1+1/2)=1/3`, matching its independently audited sign subsequences. |

## Boundary and correction decision

No mathematical correction is required.  The evidence is valid only after
reading `T_L` as the sufficiently-large root, as its definition and the
underlying log-power cutoff proof already do.  This is a conventional proof
audit, not a Lean formalization or a literature/priority audit.  It supports
promotion from `audit_pending` to an independently audited scoped atom only;
it does not authorize manuscript integration or any publication claim.
