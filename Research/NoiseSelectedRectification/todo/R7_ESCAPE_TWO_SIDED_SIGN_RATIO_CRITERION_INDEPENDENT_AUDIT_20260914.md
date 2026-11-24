# Independent audit: R7 two-sided escaped-sign ratio criterion (2026-09-14)

Status: **passed for the stated two-sided, sign-marginal criterion.** This
audit checks only
`R7_ESCAPE_TWO_SIDED_SIGN_RATIO_CRITERION_EVIDENCE_20260914.md` in the exact
R7 log-power Gaussian family. It gives no priority, novelty, general
noncompact-fibre, joint-total-variation, manuscript-integration, or
submission claim.

## Scope and notation checked

Fix `eta <= 1`.  With the established R7 notation, write

```text
w_eta(t) = 1/(sqrt(t(1+t)) [log(e+t)]^eta),
H_eta(T) = integral_0^T w_eta(t) dt,
S_L(t) = t - 2L - log(1+t) - 2 eta log(log(e+t)),
M_L = H_eta(T_L),
```

where `T_L` is the sufficiently-large root of `S_L=0`.  The checked
coefficients are `d_s(t)=a_s(H_eta(t))`, with the fixed Borel bounds
`0<c0<=a_s<=c1<infinity`, and

```text
A_s(M)=integral_0^M du/a_s(u),
R(M)=A_+(M)/(A_+(M)+A_-(M)).
```

## Audit findings

| obligation | result | independent check |
| --- | --- | --- |
| Cutoff side split | **pass** | Put `g(t)=S_L(t)+2L`.  For `eta<=0`, `g'(t)>0` on `(0,infinity)`.  For `0<eta<=1`, `g'` first is negative and then positive, while the selected root is on its increasing branch.  Since the target value `2L` is positive, this gives `S_L<=0` below the large root and `S_L>=0` above it. |
| Uniform replacement, both signs | **pass** | Below the root set `q=exp(S_L(t)) in [0,1]`.  Rationalization gives `0<=d^{-1}-(d^2+q)^(-1/2)<=q/(2c0^3)`, and `q<=4(1-(1+q)^(-1/2))`.  Thus the inner discrepancy is at most a constant depending only on `c0` times `integral_0^(T_L) w_eta(1-D_L)`, with `D_L=(1+exp(S_L))^(-1/2)`.  Above the root, `(d^2+exp(S_L))^(-1/2)<=exp(-S_L/2)`.  The detailed base cutoff proof bounds the corresponding inner-loss and outer-tail integrals by `o(M_L)` for fixed `eta<=1`.  The constants do not depend on `d`; applying this independently to `d_+` and `d_-` is valid. |
| Cumulative-coordinate calculation | **pass** | `H_eta` is absolutely continuous with positive derivative `w_eta`.  Hence `integral_0^(T_L) w_eta(t)/a_s(H_eta(t)) dt=A_s(M_L)` for each sign.  The two branch integrals are therefore `I_s(L)=A_s(M_L)+o(M_L)`. |
| Equal sign factors | **pass** | The signed change `t=x^2` supplies factor `1/2` on each branch.  Therefore the exact positive sign probability is `I_+/(I_++I_-)`; there is no residual Gaussian or factor-two asymmetry. |
| Denominator perturbation | **pass** | The coefficient bounds give `M/c1<=A_s(M)<=M/c0`, so `A_+(M_L)+A_-(M_L)>=2M_L/c1`.  Writing `I_s=A_s+e_sM_L`, with `e_s->0`, the numerator and denominator quotient differ from `A_+/(A_++A_-)` by `O(|e_+|+|e_-|)`.  This proves `P_epsilon(X>0)-R(M_L)->0` without an unstated relative-error assumption. |
| Coverage of all large cumulative masses | **pass** | On the large-root branch `L=g(T)/2` is continuous, strictly increasing, and unbounded.  For `eta<=1`, `H_eta` is continuous, strictly increasing, and unbounded.  Their composition maps a tail of `L` onto every sufficiently large `M`, rather than merely a cofinal sequence. |
| Necessary-and-sufficient step | **pass** | If `R(M)` converges, the approximation gives sign convergence.  Conversely, sign convergence and the approximation give convergence of `R(M_L)`.  The previous full-range parametrization transfers that limit to all large `M`.  This does not require either `A_s(M)/M` to converge separately. |
| Alternating-block ratio calculation | **pass** | The repaired construction assigns `b=1` on `[0,R_0)`, then values one and two to even and odd blocks.  Its terminal block calculation gives `A_+(R_(n+1))/R_(n+1)` tending to `1` or `1/2`; `a_-=2b` gives `A_-=A_+/2` exactly for every `M>0`, hence `R=2/3` at every positive cumulative mass.  The two individual reciprocal-Cesaro means oscillate, respectively between `1,1/2` and `1/2,1/4`. |

## Disposition and boundary

The repaired evidence defines `b` on all of `[0,infinity)`, so the identity
`A_-(M)=A_+(M)/2` and the constant ratio `R(M)=2/3` are valid for every
`M>0`, not merely asymptotically.  The two-sided criterion is independently
audited at its stated sign-marginal scope.  It still needs separate readable
primary-source comparison before any manuscript or priority promotion, and
remains `priority_unverified`.
