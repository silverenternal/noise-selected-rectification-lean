# R7 two-sided escaped-sign ratio criterion evidence (2026-09-14)

Status: **conventional proof complete and independently audited for the
displayed exact family; readable source comparison pending.** This is not a
priority, originality, general noncompact-fibre, joint-TV, or submission
claim.

## Proposition

Fix `eta <= 1` in the R7 log-power Gaussian family. Write `H=H_eta` and
`M_L=H(T_L)`. Let Borel `a_+,a_-:[0,infinity)->(0,infinity)` satisfy
`0<c0<=a_s<=c1<infinity`, and set

```text
c(x)=a_+(H(x^2)) for x>=0,  c(x)=a_-(H(x^2)) for x<0,
A_s(M)=integral_0^M du/a_s(u),
R(M)=A_+(M)/(A_+(M)+A_-(M)).
```

Then `P_epsilon(X>0)-R(M_L)->0`. The posterior sign marginal converges as
`epsilon->0` iff `R(M)` converges as `M->infinity`; the positive limit is
that limit.

## Proof

For measurable `d:[0,infinity)->[c0,c1]`, the established log-power cutoff
estimate is uniform in `d`:

```text
integral_0^infinity w_eta(t)/sqrt(d(t)^2+exp(S_L(t)))dt
= integral_0^(T_L)w_eta(t)/d(t)dt + o(M_L).                 (1)
```

Below `T_L`, rationalization and `d>=c0` bound the loss by a fixed multiple
of the already controlled inner-loss integral. Above `T_L`, the integrand is
at most `exp(-S_L(t)/2)`, giving the controlled outer-tail integral. Both are
`o(M_L)` for `eta<=1`, uniformly in `d`.

Apply (1) to `d_s(t)=a_s(H(t))`. Under `u=H(t)`,
`du=w_eta(t)dt`, so the two unsigned branch integrals satisfy

```text
I_s(L)=A_s(M_L)+o(M_L).                                     (2)
```

Exact Gaussian normal integration gives equal factors `1/2` on the signs:

```text
P_epsilon(X>0)=I_+(L)/(I_+(L)+I_-(L)).                      (3)
```

Because `A_s(M)>=M/c1`, the denominator is bounded below by a positive
multiple of `M_L`. Substituting (2) into (3) proves the approximation.

The established R7 cutoff analysis shows `L -> M_L` is continuous and takes
every sufficiently large positive value. Hence convergence of `R(M)` implies
sign convergence. Conversely, sign convergence and the approximation imply
convergence of `R(M_L)`; the cutoff-coordinate surjectivity then gives
convergence of `R(M)`. This proves the iff.

## Separating example

Let `R_0=2`, `R_(n+1)=R_n^2`, define `b=1` on `[0,R_0)`, and set `b=1` on
the even blocks and `b=2` on the odd blocks `[R_n,R_(n+1))`.  This defines
a Borel `b:[0,infinity)->{1,2}`. The terminal block dominates at its
endpoint, so for
`a_+=b`, `A_+(R_(n+1))/R_(n+1)` has subsequential limits `1` and `1/2`.
For `a_-=2b`, `A_-(M)=A_+(M)/2` exactly. Thus neither individual branch
mean converges, while

```text
R(M)=A_+(M)/(A_+(M)+A_+(M)/2)=2/3
```

for every `M>0`; the sign marginal converges to positive mass `2/3`.

## Boundary and next gate

The proof is confined to the exact two-dimensional R7 Gaussian family,
`eta<=1`, and globally positive bounded Borel coefficients in the displayed
`H_eta(x^2)` form. It does not control escaped or normal coordinates jointly.
`R7_ESCAPE_TWO_SIDED_SIGN_RATIO_CRITERION_INDEPENDENT_AUDIT_20260914.md`
checks the uniform error, ratio algebra, cutoff-coordinate surjectivity, and
the fully defined block calculation. Readable primary theorem comparison
remains separately necessary before any priority wording or manuscript
integration.
