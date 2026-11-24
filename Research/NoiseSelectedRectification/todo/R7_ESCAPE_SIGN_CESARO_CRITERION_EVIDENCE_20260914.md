# R7 escape sign Cesaro criterion: conventional proof (2026-09-14)

Status: **proved at the stated sign-marginal scope; independent audit
pending.** This is the positive companion to the oscillation boundary. It
does not prove a joint escaped total-variation law, a general slowly-varying
theorem, novelty, or submission readiness.

## Exact proposition

Fix `eta <= 1`, put `H=H_eta`, and take a Borel function
`a:[0,infinity)->(0,infinity)` with `0<c0<=a<=c1<infinity`. Define

```text
c(x)=a(H(x^2))  for x>=0,       c(x)=1  for x<0,
A(M)=integral_0^M a(u)^(-1) du.
```

For the exact R7 likelihood, let `P_epsilon` be the normalized posterior
and let `M_L=H(T_L)`. Then

```text
P_epsilon(X>0) - A(M_L)/(A(M_L)+M_L) -> 0.                (C1)
```

The sign marginal converges as `epsilon -> 0` if and only if
`A(M)/M -> q` for some `q`. In that case its positive-sign limit is
`q/(1+q)`.

## Uniform branch calculation

For a measurable `d` in `[c0,c1]`, define

```text
I_L(d)=integral_0^infinity
 w_eta(t)/sqrt(d(t)^2+exp(S_L(t))) dt.
```

The following replacement is uniform in `d`:

```text
I_L(d)=integral_0^(T_L) w_eta(t)/d(t) dt+o(M_L).           (C2)
```

To see this, use that `S_L(t)<=0` below `T_L` and `S_L(t)>=0` above it.
For `q in [0,1]` and `d>=c0`, direct rationalization gives

```text
0 <= d^(-1)-(d^2+q)^(-1/2) <= q/(2c0^3).
```

Since `q <= 4(1-(1+q)^(-1/2))` on `[0,1]`, the inner error is bounded by a
constant depending only on `c0` times the base inner-loss integral
`integral_0^(T_L) w_eta(1-D_L)`, where
`D_L=(1+exp(S_L))^(-1/2)`. Above the cutoff,

```text
(d^2+exp(S_L))^(-1/2) <= exp(-S_L/2),
```

so the outer error is bounded by the base outer-tail integral. The existing
log-power cutoff proof makes both errors `o(M_L)` for `eta<=1`, proving
(C2) without a tail-limit assumption.

Apply (C2) to `d(t)=a(H(t))`. The monotone substitution `u=H(t)` gives

```text
I_L^+=A(M_L)+o(M_L),       I_L^-=M_L+o(M_L).               (C3)
```

The exact signed Gaussian fibre calculation has
`K_L^c=(I_L^++I_L^-)/2`, hence

```text
P_epsilon(X>0)=I_L^+/(I_L^++I_L^-).
```

Equation (C3), together with `A(M)/M in [c1^(-1),c0^(-1)]`, proves (C1).

## Necessary and sufficient conclusion

The large cutoff root is continuous and strictly increasing in `L` after a
fixed threshold, and `H` is continuous and strictly increasing. Thus `M_L`
continuously traverses all sufficiently large positive values as
`epsilon=e^(-L)->0`. If `A(M)/M -> q`, (C1) gives the stated sign limit.
Conversely, if the sign marginal converges, (C1) and the continuous inverse
of `r -> r/(1+r)` on `[c1^(-1),c0^(-1)]` force `A(M_L)/M_L`, hence
`A(M)/M`, to converge. This proves the iff assertion.

For the alternating blocks in
`R7_ESCAPE_COEFFICIENT_OSCILLATION_EVIDENCE_20260914.md`, the reciprocal
Cesaro mean has subsequential limits one and one half. The criterion yields
`1/2` and `1/3`, providing its regression check.

## Boundary

The result exactly characterizes only the sign marginal in the stated
one-sided construction. It does not characterize joint escaped laws: those
require distributional information about `a(H(t))` across the whole
adaptive coordinate, not merely its cumulative reciprocal mean. It has no
claim for two varying sign branches, `eta>1`, or arbitrary noncompact
fibres. Independent audit is required before manuscript integration.
