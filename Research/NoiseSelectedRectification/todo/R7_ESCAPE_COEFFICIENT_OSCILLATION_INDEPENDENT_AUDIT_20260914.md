# Independent audit: R7 escape coefficient oscillation (2026-09-14)

Status: **passed for the stated fixed-coefficient counterexample.** This is
an adversarial check of
`R7_ESCAPE_COEFFICIENT_OSCILLATION_EVIDENCE_20260914.md` against the exact
log-power normalizer calculation in
`manuscript/r2_beta_phase/log_tail_logpower_asymmetric_coefficient_standalone.tex`.
It makes no priority, publication, necessary-and-sufficient, or general
slow-variation claim.

## Scope checked

For each fixed `eta <= 1`, let

```text
w_eta(t) = 1/(sqrt(t(1+t)) [log(e+t)]^eta),
H_eta(T) = integral_0^T w_eta(t) dt,
S_L(t) = t - 2L - log(1+t) - 2 eta log(log(e+t)).
```

The audit checks the Borel coefficient which is one on the negative branch
and, on the positive branch, is `a(H_eta(x^2))`, where `a` alternates between
one and two on the blocks `[R_n,R_(n+1))`, with `R_0=2` and
`R_(n+1)=R_n^2`. Since `H_eta` is continuous, strictly increasing, and
unbounded exactly in the displayed range, this does define a fixed Borel
coefficient in `[1,2]` having no positive tail limit.

## Checks

| item | result | audit evidence |
| --- | --- | --- |
| Block endpoints | **pass** | If the block ending at `R_(n+1)` has value `d`, then `A(R_(n+1))=A(R_n)+d^(-1)(R_(n+1)-R_n)`. As `0 <= A(R_n) <= R_n`, its difference from `d^(-1)R_(n+1)` is at most `R_n`. Thus `A(R_(n+1))/R_(n+1)` tends to `1` or `1/2` on the respective alternating terminal blocks. |
| Cutoff parametrization | **pass** | With `t_n=H_eta^(-1)(R_n)` and `L_n=(t_n-log(1+t_n)-2 eta log(log(e+t_n)))/2`, one has `S_(L_n)(t_n)=0`. For all large `n`, `L_n` is positive and tends to infinity, and `t_n` is the large cutoff root in `[L_n,4L_n]`. Hence `M_(L_n)=R_n` and `epsilon_n=exp(-L_n)->0`. |
| Uniform cutoff replacement | **pass** | For every measurable `1 <= d <= 2`, put `D_L=(1+exp(S_L))^(-1/2)`. Below the large cutoff, monotonicity in `d` gives `0 <= d^(-1)-(d^2+exp(S_L))^(-1/2) <= 1-D_L`; above it gives `0 <= (d^2+exp(S_L))^(-1/2) <= D_L`. These are precisely bounded by the base inner-loss and outer-tail terms used in the critical-phase cutoff proof. The detailed base estimate makes each term `o(1)`, hence `o(H_eta(T_L))` because `H_eta(T_L)->infinity` for `eta <= 1`. This establishes the needed uniformity without any tail-limit hypothesis. |
| Pullback and cumulative mass | **pass** | Taking `d(t)=a(H_eta(t))`, the monotone substitution `u=H_eta(t)` gives `integral_0^(T_L) w_eta(t)/d(t) dt=A(H_eta(T_L))`. The negative branch uses `d=1` and has leading mass `H_eta(T_L)`. |
| Gaussian-fibre and sign factors | **pass** | The exact formula is `K_L^c=(I_L^++I_L^-)/2`, where each signed `t=x^2` branch supplies its own factor `1/2`. Therefore the exact positive-sign probability is `I_L^+/(I_L^++I_L^-)`; no missing factor of two or residual Gaussian normalizer remains. |
| Subsequence limits | **pass** | At terminal blocks of value one, `(I_L^+,I_L^-)/M_L -> (1,1)`, so the positive-sign probability tends to `1/2`. At terminal blocks of value two, it tends to `(1/2,1)`, so the probability tends to `(1/2)/(1/2+1)=1/3`. The limits differ. |

## Disposition and boundary

The sign marginal fails to converge along `epsilon -> 0`; consequently no
joint total-variation limit can exist for this coefficient, since
total-variation convergence passes to measurable marginals. The result is a
valid sharpness counterexample to deleting the positive one-sided coefficient
limit from the stated universal escape-law proposition.

It does **not** say that a one-sided tail limit is necessary for convergence:
an oscillatory coefficient can still have a convergent reciprocal cumulative
average. It also does not cover `eta > 1`, changing block schedules,
unbounded or vanishing coefficients, arbitrary noncompact fibres, novelty,
or journal readiness. No correction to the blueprint or conventional proof
record is warranted by this audit.
