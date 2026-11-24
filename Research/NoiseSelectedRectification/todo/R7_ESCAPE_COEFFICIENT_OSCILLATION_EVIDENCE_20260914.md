# R7 escape coefficient oscillation: conventional proof record (2026-09-14)

Status: **proved as a scoped counterexample; independent audit pending.**
This proves the blueprint in
`R7_ESCAPE_COEFFICIENT_OSCILLATION_BLUEPRINT_20260914.md` for `eta <= 1`.
It is a falsification boundary for Proposition 6, not a priority, novelty,
necessary-and-sufficient, general slowly-varying, or submission claim.

## Statement and construction

For every fixed `eta <= 1`, let `H=H_eta`, set `R_0=2` and
`R_(n+1)=R_n^2`, and take a Borel `a:[0,infinity)->{1,2}` which alternates
the values one and two on the successive intervals `[R_n,R_(n+1))`.  Define

```text
c(x)=a(H(x^2))  (x>=0),             c(x)=1  (x<0).
```

The continuity, strict increase, and unboundedness of `H` make `c` Borel,
bounded between one and two, and without a positive-side limit.  This fixed
coefficient makes the posterior sign law for `F_(eta,c)` fail to converge as
`epsilon -> 0`.

Put `A(M)=integral_0^M a(u)^(-1) du`.  If the terminal block ending at
`R_(n+1)` has value `d in {1,2}`, then

```text
abs(A(R_(n+1))/R_(n+1)-d^(-1)) <= R_n/R_(n+1) -> 0.        (O1)
```

The bound follows because the earlier contribution is at most `R_n` and the
terminal contribution is exactly `d^(-1)(R_(n+1)-R_n)`.  Thus the two
alternating endpoint subsequences give limits one and one half.

## Coefficient-uniform cutoff lemma

Let `T_L` be the unperturbed cutoff, `M_L=H(T_L)`, and write

```text
I_L(d)=integral_0^infinity
  w_eta(t)/sqrt(d(t)^2+exp(S_L(t))) dt.
```

The log-power transition proof used for equation (19) in the active R7
extension has the following uniform version for every measurable
`1<=d(t)<=2`:

```text
I_L(d) = integral_0^(T_L) w_eta(t)/d(t) dt + o(H(T_L)).    (O2)
```

No tail limit is used here.  Split at a transition window around `T_L` whose
width tends to infinity and is `o(T_L)`.  Below it, the elementary difference
between `(d^2+q)^(-1/2)` and `d^(-1)`, with `q=exp(S_L)`, is uniformly
bounded by its `d=1` counterpart.  Above it, the integrand is bounded by
`w_eta exp(-S_L/2)`.  The pre-existing cutoff estimates make both outer
errors `o(H(T_L))`, and the window has `H`-mass `o(H(T_L))`; these bounds are
uniform over `d in [1,2]`.

More explicitly, with `D_L=(1+exp(S_L))^(-1/2)`, monotonicity in `d` gives
for `t<=T_L`

```text
0 <= d(t)^(-1)-(d(t)^2+exp(S_L(t)))^(-1/2) <= 1-D_L(t),
```

and for `t>=T_L`

```text
0 <= (d(t)^2+exp(S_L(t)))^(-1/2) <= D_L(t).
```

Consequently the absolute error in (O2) is bounded by

```text
integral_0^(T_L) w_eta(t)(1-D_L(t)) dt
 + integral_(T_L)^infinity w_eta(t)D_L(t) dt,
```

which is `o(H(T_L))` by the inner-loss/outer-tail cutoff estimates already
proved in `log_tail_logpower_critical_phase_extension.tex`.  This establishes
the required uniformity directly.

Apply (O2) to `d(t)=a(H(t))` and to `d=1`.  The substitution `u=H(t)` gives

```text
I_L^+ = A(M_L)+o(M_L),       I_L^- = M_L+o(M_L).            (O3)
```

## Incompatible sign subsequences

For `t_n=H^(-1)(R_n)`, define

```text
L_n=(t_n-log(1+t_n)-2 eta log(log(e+t_n)))/2,
epsilon_n=exp(-L_n).
```

The cutoff identity gives `T_(L_n)=t_n`, hence `M_(L_n)=R_n` and
`epsilon_n -> 0`.  Exact Gaussian fibre integration gives

```text
P_(epsilon)(X>0)=I_L^+/(I_L^++I_L^-).
```

By (O1)--(O3), this tends to `1/2` along endpoints whose terminal block is
one, and to `1/3` along those whose terminal block is two.  The sign marginal
has no weak limit.  Since joint total-variation convergence implies
convergence of every measurable marginal, the escaped joint-TV conclusion
fails for this bounded positive Borel coefficient.

## Boundary

This proves only that tail oscillation can destroy the universal escape law.
It does not prove pointwise one-sided limits necessary: other oscillatory
coefficients may have convergent reciprocal Cesaro averages.  It does not
apply to `eta>1`, whose tight-law proof uses direct integrability.  An
independent audit must check (O2), endpoint indexing, and the sign-normalizer
factor before manuscript integration.
