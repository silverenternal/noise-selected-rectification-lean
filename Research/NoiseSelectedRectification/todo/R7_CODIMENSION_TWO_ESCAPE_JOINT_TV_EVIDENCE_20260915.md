# R7 codimension-two escape: cumulative-coordinate joint TV evidence (2026-09-15)

Status: **conventional proof complete for the displayed exact Borel-family;
independently audited in
`R7_CODIMENSION_TWO_ESCAPE_JOINT_TV_INDEPENDENT_AUDIT_20260915.md`.** This exact finite-dimensional atom does not
establish novelty, priority, a general noncompact-fibre theorem, Q2 status,
or submission readiness. It is integrated into the manuscript; the
post-integration replay is
R7_CODIMENSION_TWO_ESCAPE_JOINT_TV_POST_INTEGRATION_REPLAY_20260915.md.

## Statement

Use the exact model fixed in `R7_CODIMENSION_TWO_GAUSSIAN_ESCAPE_EVIDENCE_20260915.md`:

```text
F_b(x,y) = exp(-x^2/4) b_s(|x|) y,
s(x)=+ for x>=0 and s(x)=- for x<0,
0<c0<=b_s(t)<=c1,
```

where `X` is standard normal and `Y` is a two-dimensional standard normal.
Let `P_(b,epsilon)` be the Gaussian law tilted by `exp(-|F_b|^2/(2 epsilon^2))`.
Set

```text
L=log(1/epsilon), T=T_L=2 sqrt(L),
A_s(t)=integral_0^t b_s(r)^(-2) dr,
B=A_-(T)+A_+(T), p_-=A_-(T)/B.
```

For `t=|X|<=T`, define

```text
U_epsilon = A_-(t)/B                  if X<0,
            (A_-(T)+A_+(t))/B         if X>=0.
```

For `t>T`, retain the branch and clip its coordinate: set `U_epsilon=p_-`
for `X<0` and `U_epsilon=1` for `X>=0`. Put

```text
W_epsilon=F_b(X,Y)/epsilon.
```

Then, on `[0,1] x R^2`,

```text
Law_(P_(b,epsilon))(U_epsilon,W_epsilon)
  ->_TV Unif(0,1) tensor N_2(0,I_2).                              (JTV)
```

The clipping creates endpoint atoms at fixed `epsilon`, but their combined
mass vanishes. This cumulative coordinate is appropriate for arbitrary
bounded Borel `b_s`; no linear `X/T` conclusion is asserted.

## Exact transformed density

Write `phi_2(w)=(2 pi)^(-1) exp(-|w|^2/2)`,

```text
S_L(t)=t^2/2-2L,
r_s(t,w)=exp(-exp(S_L(t))*|w|^2/(2 b_s(t)^2)).
```

On either half-line, use the fibrewise bijection

```text
w=exp(-t^2/4)b_s(t)y/epsilon,
dy=epsilon^2 exp(t^2/2)b_s(t)^(-2) dw.
```

Multiplying the two prior densities, likelihood, and Jacobian gives exactly

```text
epsilon^2/sqrt(2 pi) * b_s(t)^(-2) phi_2(w) r_s(t,w) dt dw.          (1)
```

Let

```text
I=I_-(L)+I_+(L),
I_s(L)=integral_0^infinity dt/(b_s(t)^2+exp(S_L(t))).
```

Integrating (1) in `w` gives `Z_b(epsilon)=epsilon^2 I/sqrt(2 pi)`. Thus,
after normalization, (1) divided by `I` is the exact joint density in
`(s,t,w)`.

## Quantitative L1 certificate

For `0<=t<=T`, direct normal integration gives

```text
int_R2 phi_2(w)(1-r_s(t,w)) dw
 =1-(1+exp(S_L(t))/b_s(t)^2)^(-1)
 <=exp(S_L(t))/c0^2.                                               (2)
```

The existing cutoff estimates are, on each branch,

```text
int_0^T exp(S_L(t)) dt <=2/T,
int_T^infinity exp(-S_L(t)) dt <=1/T.                              (3)
```

Define the inner deficit and tail mass on the unnormalized `I` scale:

```text
D=sum_s int_0^T b_s(t)^(-2) int phi_2(w)(1-r_s(t,w)) dw dt,
J=sum_s int_T^infinity b_s(t)^(-2) int phi_2(w)r_s(t,w) dw dt.
```

By (2), (3), and `b_s^(-2)<=c0^(-2)`,

```text
D<=4/(c0^4 T).                                                     (4)
```

For the tail, exact normal integration yields
`b_s^(-2) int phi_2 r_s=1/(b_s^2+exp(S_L))<=exp(-S_L)`, whence

```text
J<=2/T.                                                            (5)
```

The normalizer relation is exact:

```text
I=B-D+J, hence |I-B|<=D+J.                                         (6)
```

Since `B>=2T/c1^2`, for all sufficiently large `L`, `I>=T/c1^2`. On the
non-atomic interior, the change to `U_epsilon` transforms
`b_s(t)^(-2)dt` exactly to `B du`. The actual interior density relative to
`du dw` is therefore

```text
(B/I) r_s(t_s(u),w) phi_2(w),                                      (7)
```

and its singular endpoint mass is `J/I`. Relative to
`Q=Unif(0,1) tensor N_2(0,I_2)`, the triangle inequality, (2), and (6) give

```text
d_TV(Law(U_epsilon,W_epsilon),Q)
 <=(|B-I|+D+J)/(2I)
 <=(D+J)/I
 <=(4/c0^4+2)c1^2/T^2.                                             (8)
```

This proves (JTV), including the normal coordinate, rather than merely its
marginal.

## Why this coordinate is needed

The Borel assumptions permit a concrete linear-coordinate falsifier.  Set
`b(t)=1` on `[2^(2k),2^(2k+1))` and `b(t)=2` on
`[2^(2k+1),2^(2k+2))`, for `k>=0`, and define it arbitrarily in `[0,1)`;
use this same coefficient on both signs.  With
`A(T)=integral_0^T b(t)^(-2) dt`, the ideal inner law of `V=t/T` has density
`T b(Tv)^(-2)/A(T)`.  Along `T_n=2^(2n)`, direct summation of the dyadic
blocks gives `A(T_n)/T_n -> 1/2` and
`P(V in [1/2,1]) -> 1/4`.  Along `T'_n=2^(2n+1)`, it gives
`A(T'_n)/T'_n -> 3/4` and
`P(V in [1/2,1]) -> 2/3`.  (The contribution from `[0,1)` is fixed and
vanishes after division by either scale.)  The inner-deficit/tail estimate
above transfers these distinct limits to the actual tilted law.  Thus a
linear `|X|/T_L` law is false at this Borel scope. The cumulative map removes
exactly this permitted coefficient variation.

Leaving `Y` unscaled also cannot give (JTV): its conditional collapse scale
is `epsilon exp(t^2/4)/b_s(t)`. The coordinate `W=F_b/epsilon` is the finite
normal variable singled out by (1).

## Scope and audit queue

* The proof uses the exact two-dimensional normal block, critical decay
  `exp(-x^2/4)`, and the Borel coefficient floor and ceiling. It is not a
  general codimension-two or noncompact-fibre theorem.
* It provides no source comparison, priority/originality claim, Q2 result,
  or submission disposition.
* `R7_CODIMENSION_TWO_ESCAPE_JOINT_TV_INDEPENDENT_AUDIT_20260915.md`
  independently checks the Jacobian/constants, endpoint singular component,
  estimates (4)--(8), and the Borel cumulative-coordinate change of
  variables.  Manuscript use remains separately gated.
