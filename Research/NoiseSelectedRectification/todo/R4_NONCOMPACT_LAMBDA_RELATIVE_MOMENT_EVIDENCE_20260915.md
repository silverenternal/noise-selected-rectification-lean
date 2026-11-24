# R4 noncompact-lambda relative moment evidence

Date: 2026-09-15

Status: **proved as a scalar analytic atom; not independently audited; not
integrated; `priority_unverified`.**

This record proves the first proof node of
`R4_NEXT_ADMISSIBLE_PROOF_ATOM_20260915.md`.  It supplies a global relative
moment bound for the literal R4 kernel and derives the corresponding
relative evidence and total-variation inequalities.  It does not establish a
general normal-form theorem, priority, novelty, Q2 fit, or submission
readiness.

## Statement

Fix positive integers `m,n`, put `p=m+n`, and for `lambda in R` write

```text
h_lambda(y) = exp(-y^(2m)(y-lambda)^(2n)/2),
H(lambda)   = integral_R h_lambda(y) dy,
M_alpha(lambda) = integral_R abs(y)^alpha h_lambda(y) dy.
```

For every `0<alpha<=1`, there is a finite constant `B_(m,n,alpha)` such
that

```text
M_alpha(lambda) <= B_(m,n,alpha) (1+abs(lambda))^alpha H(lambda)
                                                               for all lambda.  (MR)
```

Let `rho:R->[0,infinity)` be bounded, let `rho(0)>0`, and assume its global
Holder bound

```text
abs(rho(x)-rho(z)) <= A_alpha abs(x-z)^alpha.                 (H)
```

Set `delta=epsilon^(1/p)`.  At `tau=delta*lambda`, let
`P_(epsilon,lambda)` be the normalized law of `X/delta`, and let
`Pi_lambda` have density `h_lambda/H(lambda)`.  Define

```text
theta_(epsilon,lambda)
 = A_alpha B_(m,n,alpha) delta^alpha (1+abs(lambda))^alpha/rho(0).
```

Then

```text
abs(E_(epsilon,delta*lambda)(R)/(delta*rho(0)*H(lambda))-1)
 <= theta_(epsilon,lambda),                                  (RE)

d_TV(P_(epsilon,lambda),Pi_lambda)
 <= theta_(epsilon,lambda)/(1-theta_(epsilon,lambda))        (RTV)
```

whenever `theta_(epsilon,lambda)<1`.  Thus, for every path
`epsilon -> 0`, `tau -> 0` of either sign, with `lambda=tau/delta`, both
the relative evidence error and the displayed TV distance tend to zero.
The last conclusion uses exactly

```text
delta^alpha(1+abs(lambda))^alpha = (delta+abs(tau))^alpha -> 0.
```

## Explicit finite constants for (MR)

Put

```text
c_n = 2^(-2n-1),
a_n = exp(-(3/2)^(2n)/2),
g_2(y) = 1_{abs(y)<4} + exp(-c_n abs(y)^(2p)),
G_(m,n,alpha) = integral_R abs(y)^alpha g_2(y) dy,
b_(m,n) = 2 exp(-3^(2n)/2).
```

All of `G_(m,n,alpha)` and `b_(m,n)` are finite with `b_(m,n)>0`.  Also set

```text
K_(m,n,alpha) = sup_(r>=0) r^alpha exp(-c_n r^(2p)/2),
S_(m,n,alpha) = sup_(L>=2) L^(n/m-alpha) exp(-c_n L),
C_(m,n,alpha) = 2 K_(m,n,alpha) S_(m,n,alpha)/(c_n a_n),
B_(m,n,alpha) = max(G_(m,n,alpha)/b_(m,n), 2^alpha+C_(m,n,alpha)).
```

These are explicit named finite constants, with no compact set hidden in the
definition.  Indeed `r^alpha exp(-c_n r^(2p)/2)` is continuous, vanishes at
infinity, and is bounded on `[0,infinity)`.  The same argument shows that
`L^(n/m-alpha) exp(-c_n L)` is bounded on `[2,infinity)`, including when its
polynomial exponent is negative.  Finally `G` is the sum of a compact
integral and a polynomial-exponential tail integral.

## Proof of the relative moment bound

The simultaneous reflection `(y,lambda) -> (-y,-lambda)` gives

```text
h_(-lambda)(-y)=h_lambda(y),
H(-lambda)=H(lambda),
M_alpha(-lambda)=M_alpha(lambda).
```

It therefore suffices to take `lambda=L>=0`.

For `0<=L<=2`, the usual compact-window argument gives `h_L<=g_2`: outside
`abs(y)>=4`, one has `abs(y-L)>=abs(y)/2`, while on the remaining interval
`h_L<=1`.  On `abs(y)<=1`,

```text
y^(2m)(y-L)^(2n)/2 <= 3^(2n)/2,
```

so `H(L)>=b_(m,n)`.  Hence

```text
M_alpha(L)/H(L) <= G_(m,n,alpha)/b_(m,n)
                 <= B_(m,n,alpha)(1+L)^alpha.              (1)
```

Now take `L>=2`.  On the root-zero interval

```text
I_L = {y=L^(-n/m)u : abs(u)<=1},
```

one has `abs(y-L)<=L+1<=3L/2`, and therefore

```text
y^(2m) abs(y-L)^(2n) <= (3/2)^(2n).
```

The interval has length `2L^(-n/m)`, so

```text
H(L) >= 2a_n L^(-n/m).                                     (2)
```

Split `M_alpha(L)` into `abs(y)<=2L` and its complement.  The first part is
at most `(2L)^alpha H(L)`.  For `y>2L`,
`abs(y-L)>=abs(y)/2`; for `y<-2L`, `abs(y-L)>=abs(y)`.  Thus on both tails,

```text
h_L(y) <= exp(-c_n abs(y)^(2p)).
```

Call the resulting tail moment `Q(L)`.  By the definition of `K`,

```text
Q(L)
 <= 2 K_(m,n,alpha) integral_(2L)^infinity
       exp(-c_n r^(2p)/2) dr
 <= 4 K_(m,n,alpha) exp(-c_n L)/c_n.                        (3)
```

The second inequality uses `r^(2p)>=r` for `r>=1`.  Dividing (3) by (2)
and using the definition of `S` yields

```text
Q(L)/H(L)
 <= C_(m,n,alpha) L^alpha.
```

Therefore

```text
M_alpha(L)/H(L)
 <= (2^alpha+C_(m,n,alpha))L^alpha
 <= B_(m,n,alpha)(1+L)^alpha.                              (4)
```

Equations (1), (4), and reflection prove (MR) for all real `lambda`.

## Relative evidence and TV consequence

The exact scale change is

```text
E_(epsilon,delta*lambda)(R)
 = delta integral_R rho(delta y)h_lambda(y)dy.
```

Let `F(y)=rho(delta y)h_lambda(y)`, `G(y)=rho(0)h_lambda(y)`,
`A=integral F`, and `C=integral G=rho(0)H(lambda)`.  Holder continuity and
(MR) give

```text
D := ||F-G||_1
 <= A_alpha delta^alpha M_alpha(lambda)
 <= theta_(epsilon,lambda) C.                              (5)
```

The scaled evidence identity and (5) give (RE).  If `theta<1`, then the
actual normalizer has the required lower bound

```text
A >= C-D >= (1-theta)C.                                    (6)
```

For nonnegative integrable `F,G`,

```text
d_TV(F/A,G/C) <= ||F-G||_1/A.
```

Using (5)--(6) proves (RTV), with the convention
`d_TV=||.||_1/2`.  This proves the stated path consequence and completes the
analytic atom.

## Finite boundary check and retirement condition

The path condition `tau->0` cannot be omitted.  Take `m=n=1`, the standard
Gaussian prior, and fixed `tau=1`.  It is bounded and globally Lipschitz,
but `rho(1)=exp(-1/2)rho(0) != rho(0)`.  As `epsilon->0`, the two ordinary
local substitutions at `0` and `1` give the actual probability of
`(-infinity,1/2)` as

```text
rho(0)/(rho(0)+rho(1)).
```

For the canonical law with `lambda=1/delta=epsilon^(-1/2)`, the same two equal-order
local substitutions give mass `1/2` to `(-infinity,lambda/2)`.  These are
the same event under `x=delta y`, and their limits differ.  Thus TV does
not tend to zero, proving that a version of (RTV)/(GC) for fixed nonzero
`tau` would be false.

This calculation also checks the two-contact coefficient and rejects the
invalid shortcut of replacing `rho(tau)` by `rho(0)` outside the coalescing
regime.  Retire the atom if an independent audit finds an error in either
tail inequality, the root-zero lower bound (2), or the normalization step
(6).  Narrow it to a proven order subfamily if such an error cannot be
repaired.  At present the direct proof above establishes it for every
positive integer pair `(m,n)`.

## Required next step

An independent adversarial audit must rederive (2)--(4), check the
`lambda<0` reflection and the `d_TV` factor, and verify the fixed-`tau`
counterexample before manuscript integration or any ledger promotion.
