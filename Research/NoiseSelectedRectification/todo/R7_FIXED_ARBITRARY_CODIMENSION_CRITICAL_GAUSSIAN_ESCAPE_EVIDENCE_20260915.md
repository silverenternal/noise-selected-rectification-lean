# R7 fixed arbitrary-codimension critical Gaussian escape atom (2026-09-15)

Status: **conventional calculation complete, independently audited, and
subsequently integrated for the displayed fixed-finite-dimensional Borel
family.** It does not establish a general noncompact-fibre
theorem, a literature priority result, originality, Q2 status, or submission
readiness.

## Exact finite-dimensional statement

Fix an integer `d >= 1`, constants `0 < c0 <= c1 < infinity`, and Borel
functions `b_+, b_- : [0,infinity) -> [c0,c1]`. Let `X in R` and
`Y in R^d` be independent standard Gaussian variables. With `s(x)=+` for
`x >= 0` and `s(x)=-` otherwise, define

```text
F_(d,b)(x,y) = exp(-x^2/(2d)) b_(s(x))(|x|) y,
P_(d,b,epsilon)(dx dy) proportional to
  exp(-|F_(d,b)(x,y)|^2/(2 epsilon^2)) phi_1(x) phi_d(y) dx dy.
```

Write `L=log(1/epsilon)`, `T=T_L=sqrt(2 d L)`, and

```text
A_s(M) = integral_0^M b_s(t)^(-d) dt,
B=A_-(T)+A_+(T).
```

Then the normalizer has the exact representation

```text
Z_(d,b)(epsilon) = epsilon^d/sqrt(2 pi) [I_-(L)+I_+(L)],
I_s(L) = integral_0^infinity
           (b_s(t)^2 + exp(t^2/d - 2L))^(-d/2) dt.                  (1)
```

Moreover,

```text
I_s(L)=A_s(T)+o(T),
Z_(d,b)(epsilon) ~ epsilon^d/sqrt(2 pi) B,                         (2)
P_(d,b,epsilon)(X>0)-A_+(T)/B -> 0.                                (3)
```

As `L -> infinity`, `T_L` covers `(0,infinity)`. Consequently the sign
marginal converges if and only if

```text
A_+(M)/(A_+(M)+A_-(M))
```

converges as `M -> infinity`.  For constant branches `b_s=u_s`, (2) reads

```text
Z_(d,b)(epsilon) ~ epsilon^d sqrt(2dL)/sqrt(2pi)
                    (u_+^(-d)+u_-^(-d)),
P(X>0) -> u_+^(-d)/(u_+^(-d)+u_-^(-d)).                             (4)
```

This specializes exactly to the existing `d=2` atom: `T=2 sqrt(L)` and
`F=exp(-x^2/4)b_s(|x|)y`.

## Derivation of the exact kernel and cutoff

Conditional Gaussian integration gives

```text
integral_Rd phi_d(y) exp[-b_s(t)^2 exp(-t^2/d)|y|^2/(2epsilon^2)] dy
 = (1+b_s(t)^2 exp(-t^2/d)/epsilon^2)^(-d/2).
```

After multiplication by `phi_1(t)` and extraction of `epsilon^d`, this is
exactly (1).  Put `S_L(t)=t^2/d-2L`.  At `T=sqrt(2dL)`, `S_L(T)=0`; for
`t=T-u` and `0<=u<=T`,

```text
S_L(t) = -2Tu/d+u^2/d <= -Tu/d,
integral_0^T exp(S_L(t))dt <= d/T.                                  (5)
```

For `t=T+u`, `S_L(t)>=2Tu/d`, hence

```text
integral_T^infinity exp[-d S_L(t)/2]dt <= 1/T.                      (6)
```

The elementary power-kernel comparison is valid for every `p>0`: if
`a>=a0>0`, then for `0<=q<=1`,

```text
0 <= 1/a-(a^p+q)^(-1/p) <= q/(p a0^(p+1)),
(a^p+q)^(-1/p) <= q^(-1/p)  for q>0.                               (7)
```

This is the mean-value theorem; no restriction `p>=1` is used.  Apply (7)
with `p=2/d` and `a=b_s^d`.  The leading integrand is `b_s^(-d)`, the inner
error is controlled by (5), and the outer error by (6).  This proves (2)
and then (3), because `T/c1^d <= A_s(T) <= T/c0^d`.

## Cumulative-coordinate joint-TV calculation with constants

For `t=|X|<=T`, define

```text
U_epsilon=A_-(t)/B                                      if X<0,
          (A_-(T)+A_+(t))/B                             if X>=0.
```

For `t>T`, clip to `A_-(T)/B` on the negative branch and to `1` on the
positive branch.  Let `W_epsilon=F_(d,b)(X,Y)/epsilon`.  Then, for all
sufficiently small `epsilon`, the following fully explicit estimate holds:

```text
d_TV(Law_(P_(d,b,epsilon))(U_epsilon,W_epsilon),
     Unif(0,1) tensor N_d(0,I_d))
 <= [d^2 c0^(-(d+2))+2] c1^d / T_L^2.                               (8)
```

To verify it, on either sign branch set

```text
w=exp(-t^2/(2d))b_s(t)y/epsilon,
dy=epsilon^d exp(t^2/2)b_s(t)^(-d)dw,
r_s(t,w)=exp[-exp(S_L(t))|w|^2/(2b_s(t)^2)].
```

The unnormalised pushforward density is exactly

```text
epsilon^d/sqrt(2pi) b_s(t)^(-d) phi_d(w) r_s(t,w) dt dw.             (9)
```

Let `I=I_-+I_+`.  The inner deficit and outer mass on the `I` scale are

```text
D=sum_s integral_0^T b_s(t)^(-d) integral phi_d(w)(1-r_s(t,w))dw dt,
J=sum_s integral_T^infinity b_s(t)^(-d) integral phi_d(w)r_s(t,w)dw dt.
```

Direct normal integration and `1-(1+q)^(-d/2) <= (d/2)q` yield, using
(5)--(6),

```text
D <= d^2/(c0^(d+2) T),     J <= 2/T.                                (10)
```

The normalizer identity `I=B-D+J` is exact.  Since `B>=2T/c1^d`, it gives
`I>=T/c1^d` for sufficiently large `T`.  Each `A_s` is absolutely
continuous and strictly increasing, so on the non-atomic interior its
branchwise cumulative map sends `b_s(t)^(-d)dt` exactly to `B du`.  Thus the
interior density relative to `du phi_d(w)dw` is `(B/I)r_s(t_s(u),w)`; the
clipped endpoints carry total mass `J/I`.  The standard finite-measure
comparison gives

```text
d_TV <= (D+J)/I,
```

which is (8).  The result is valid for the stated Borel scope.  As in the
already audited `d=2` case, an alternating bounded Borel coefficient defeats
universal linear `|X|/T` scaling, whereas the cumulative coordinate remains
well-defined.

## Critical-exponent and dimension falsification

The exponent `1/(2d)` is forced by a finite calculation, rather than a
cosmetic reparametrization.  Keep `b_+=b_-=1` and replace the coefficient by
`exp(-gamma x^2)`, where `gamma>0`.

* If `gamma < 1/(2d)`, dominated convergence gives

```text
epsilon^(-d) Z_(gamma,d)(epsilon)
 -> E exp(d gamma X^2) = (1-2d gamma)^(-1/2).                        (11)
```

Indeed the integrand after division by `epsilon^d` is bounded by
`exp(d gamma x^2)`, which is integrable precisely in this case.  The
critical escaping `epsilon^d sqrt(L)` normalizer therefore cannot hold.

* If `gamma > 1/(2d)`, on `x>=sqrt(L/gamma)` the conditional likelihood
factor is at least `2^(-d/2)`.  Mills' lower bound consequently gives, for
large `L`, a constant `C_(gamma,d)>0` with

```text
Z_(gamma,d)(epsilon) >= C_(gamma,d) epsilon^(1/(2gamma))/sqrt(L).
```

Since `1/(2gamma)<d`, this implies

`Z_(gamma,d)(epsilon)/(epsilon^d sqrt(L)) -> infinity`.

Thus the two noncritical regimes cannot share (2).  In particular, retaining
the codimension-two coefficient `exp(-x^2/4)` is subcritical for `d=1` and
supercritical for every `d>=3`; it is critical only for `d=2`.

## Closest-source boundary and disposition

The readable comparisons already recovered for the exact `d=2` member,
Bolthausen (1987) and Hwang (1980), concern normalized laws at compact
manifolds or finite/compact minimum sets.  For every fixed `d`, the
constant-branch member here has minimum fibre `R x {0}^d` and normal Hessian
`exp(-x^2/d) I_d`, whose infimum along that fibre is zero.  It therefore
fails the same checked compactness mechanisms.  Those sources do not yield
the displayed `epsilon^d sqrt(log(1/epsilon))` asymptotic or Borel-branch
cumulative-coordinate TV conclusion.  This transfers only a bounded
non-instantiation comparison from
`R7_CODIMENSION_TWO_GAUSSIAN_ESCAPE_PRIMARY_SOURCE_RECOVERY_20260915.md`;
it is not an exhaustive search or a priority claim.

The required independent audit is
`R7_FIXED_ARBITRARY_CODIMENSION_CRITICAL_GAUSSIAN_ESCAPE_INDEPENDENT_AUDIT_20260915.md`.
It checks (1), the `p=2/d` extension in (7), all `d` factors in (8)--(10),
and the two noncritical falsifiers. The audited atom was subsequently
integrated and replayed in
`R7_FIXED_ARBITRARY_CODIMENSION_POST_INTEGRATION_REPLAY_20260915.md`; its
bounded source comparison remains non-exhaustive and does not decide priority.
