# R2 finite-tail supercritical TV repair

Status: **passed finite-tail supercritical TV proof atom; independently
audited.** This supplies the missing supercritical total-variation argument
in `R2_NONCOMPACT_PHASE_ROBUST_EXTENSION_20260914.md`. The independent audit
is `R2_FINITE_TAIL_SUPERCRITICAL_TV_ADVERSARIAL_AUDIT_20260914.md`. It
concerns the exactly integrated scalar Gaussian product model and does not
prove a general noncompact coarea theorem, a joint `(X,Y)` limit, priority,
or novelty.

## Setting

Let `beta>1/2`, `epsilon=exp(-L)`, and let `q` be Borel and locally bounded
with finite limits `q(x)->q_s` as `x->s infinity`, for `s` in `{-,+}`. Put

```text
a=L/beta,       c=beta-1/2>0,
h_L(x)=[1+exp(2L-2 beta x^2+2q(x))]^(-1/2).
```

After the exact `Y` integration, the tilted `X` density is proportional to
`phi(x)h_L(x)`. Local boundedness together with the two finite limits gives
one `M<infinity` such that `|q(x)|<=M` on the whole line.

For `s` in `{-,+}` and `u in R`, define

```text
w_s(u) = exp(-u/2) / sqrt(1+exp(-2 beta u+2q_s)),
I = integral_R (w_-(u)+w_+(u)) du.
```

The desired limit density on counting measure times Lebesgue measure is
`w_s(u)/I`.

## Exact pushed-forward density

For `T=X^2=a+U`, the exact unnormalised density of `(sgn X,U)` is, after
removing the common factor `exp(-a/2)/(2 sqrt(2 pi a))`,

```text
g_L(s,u) = 1_{u>-a} exp(-u/2) (1+u/a)^(-1/2)
  / sqrt(1+exp(-2 beta u+2q(s sqrt(a+u)))).                  (1)
```

Write `J_L=sum_s integral_R g_L(s,u) du`. The change `x=s sqrt(a+u)`
shows exactly that

```text
Z(epsilon) = exp(-a/2)/(2 sqrt(2 pi a)) J_L,                (2)
```

and the law of `(sgn X,U)` has density `g_L(s,u)/J_L`.

For every fixed `(s,u)`, eventually `u>-a`, the factor
`(1+u/a)^(-1/2)` tends to one and
`q(s sqrt(a+u))->q_s`. Thus

```text
g_L(s,u) -> w_s(u).                                         (3)
```

## Integrability and uniform tail control

The limiting functions are integrable. For `u>=0`,
`w_s(u)<=exp(-u/2)`. For `u<0`, using
`1/sqrt(1+exp(-2 beta u+2q_s)) <= exp(beta*u-q_s)` gives

```text
w_s(u) <= exp(M) exp(c*u).                                  (4)
```

The same estimates control (1) away from the moving endpoint. Fix `B>0`.
For sufficiently large `L`, so that `a>2B`, split its left tail into

```text
(-a,-a/2),    [-a/2,-B],    and (B,infinity).
```

On `[-a/2,-B]`, `(1+u/a)^(-1/2)<=sqrt(2)`, hence

```text
integral_(-a/2)^(-B) g_L(s,u)du
 <= sqrt(2) exp(M) integral_(-infinity)^(-B) exp(c*u)du.    (5)
```

On `(B,infinity)`, the square-root factor is at most one, so

```text
integral_B^infinity g_L(s,u)du <= integral_B^infinity exp(-u/2)du.  (6)
```

For the endpoint interval, the same denominator bound and `v=a+u` give

```text
integral_(-a)^(-a/2) g_L(s,u)du
 <= exp(M) sqrt(a) exp(-c*a) integral_0^(a/2) v^(-1/2)exp(c*v)dv
 <= C_(beta,M) a exp(-c*a/2).                                (7)
```

The last expression tends to zero. Equations (5)--(7), uniformly in the
sign, show that the family `g_L` has arbitrarily small two-sided tails after
first choosing `B` and then taking `L` large.

On every compact `[-B,B]`, convergence in (3) is uniform: the square-root
factor is uniform, and the two finite tail limits of `q` are uniform once
`s sqrt(a-B)` is beyond the relevant tail threshold. Therefore

```text
J_L -> I.                                                    (8)
```

This proves at the same time that `0<I<infinity` and supplies the previously
missing normalizer control. Substitution of `a=L/beta` in (2) also gives the
already stated evidence constant

```text
Z(epsilon) sqrt(L) / epsilon^(1/(2 beta))
 -> sqrt(beta)/(2 sqrt(2 pi)) I.
```

## Total variation

Each `g_L/J_L` is a probability density for the pushed-forward law, and by
(3) and (8) it converges Lebesgue-almost everywhere, for each sign, to
`w_s/I`. The limit is a probability density by the definition of `I`.
Scheffe's lemma on the disjoint two-sign space gives

```text
d_TV(Law(sgn X, X^2-L/beta),
     (s,u) |-> w_s(u)/I) -> 0.
```

This proves the finite-tail supercritical statement, including unequal
limiting sign weights.
No symmetry is used; the fair sign in the literal model is recovered only
when `q_-=q_+`.

## Boundary

The proof uses both finite tail limits and global boundedness derived from
them plus local boundedness. It does not cover `q=o(x^2)`, regularly varying
tails, or a perturbation with no finite tail limits. The critical finite-tail
TV theorem is separately proved in
`R2_FINITE_TAIL_CRITICAL_TV_REPAIR_20260914.md`.
