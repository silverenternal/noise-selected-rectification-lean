# R7 critical asymmetric normal-coefficient tails

Status: **conventional proof complete for the exact fixed Borel-coefficient
family.**  The proof establishes no source comparison, priority, novelty, or
submission-readiness conclusion.

## Proposition

Let `X,Y` be independent standard normal variables and set

```text
a(x) = exp(-x^2/2) (1+x^2)^(1/2),
F_c(x,y) = a(x)c(x)y,
L = log(1/epsilon).
```

Let `T_L>0` solve `T_L-log(1+T_L)=2L` and set
`A_L=log(1+T_L)`.  Suppose `c:R -> (0,infinity)` is Borel and

```text
0 < c0 <= c(x) <= c1 < infinity,
c(x) -> c_+ in (0,infinity) as x -> +infinity,
c(x) -> c_- in (0,infinity) as x -> -infinity.
```

Let `P^c_epsilon` be the standard Gaussian-product law tilted by
`exp(-F_c(X,Y)^2/(2 epsilon^2))`, with normalizer `Z^c(epsilon)`.  Put

```text
R_L = log(1+X^2)/A_L,
W_epsilon = F_c(X,Y)/epsilon,
S = 1/c_+ + 1/c_-,
pi({s}) = (1/c_s)/S,  s in {-1,+1}.
```

Then, as `epsilon` decreases to zero,

```text
Z^c(epsilon)/(epsilon A_L) -> S/(2 sqrt(2 pi)),

(sign X,R_L,W_epsilon) ->TV pi tensor Unif(0,1) tensor N(0,1).
```

In particular, `A_L ~ log log(1/epsilon)`, so the evidence is asymptotic to
`epsilon log log(1/epsilon) S/(2 sqrt(2 pi))`.

## Proof

Write

```text
h(u) = (1-exp(-u))^(-1/2),
d_epsilon(u) = exp(exp(u)-1-u-2L).
```

First integrate the unnormalised Gaussian density in `y`.  For fixed `x`,
the elementary Gaussian integral gives the remaining `x` multiplier

```text
epsilon / sqrt(epsilon^2+a(x)^2 c(x)^2).
```

On the positive and negative half-lines separately, set
`x=s sqrt(exp(u)-1)`, `s in {-1,+1}`.  The substitutions `t=x^2` and
`u=log(1+t)` yield the exact formula

```text
Z^c(epsilon) = epsilon K_epsilon/sqrt(2 pi),
K_epsilon = sum_s integral_0^infinity
  h(u)/(2 sqrt(c(s sqrt(exp(u)-1))^2+d_epsilon(u))) du.                 (1)
```

For a fixed `b>0`, define

```text
H_(epsilon,b) = integral_0^infinity h(u)/sqrt(b^2+d_epsilon(u)) du.
```

The scalar critical estimate is

```text
H_(epsilon,b) = A_L/b + o(A_L).                                        (2)
```

Indeed, division inside the square root identifies it with `b^(-1)` times
the constant-one integral at noise `epsilon/b`.  Its turning point solves
`t-log(1+t)=2(L+log b)`.  Splitting there, `h-1` has integrable absolute
value, and both the inner likelihood loss and outer remainder are bounded
by geometric integrals in distance from that point.  Thus the integral is
`A_(L+log b)+O_b(1)`.  The derivative `t/(1+t)` of the turning-point
function is bounded below near its diverging root, so changing `L` to
`L+log b` changes the root by `O_b(1)`, and hence changes `A_L` by `o(A_L)`.
This proves (2).

Fix a sign `s` and a `delta` strictly between zero and `c_s`.  There is a
finite `U` for which, for `u>=U`, the corresponding signed coefficient lies
between `c_s-delta` and `c_s+delta`.  The part of its integral in (1) over
`(0,U)` is uniformly `O_U(1)`, by the global lower bound on `c` and local
integrability of `h`.  Monotonicity in the positive constant `b`, followed
by (2), gives

```text
1/(2(c_s+delta))
 <= liminf (K_(epsilon,s)/A_L)
 <= limsup (K_(epsilon,s)/A_L)
 <= 1/(2(c_s-delta)),
```

where `K_(epsilon,s)` is the signed summand in (1).  Letting `delta` tend to
zero proves

```text
K_(epsilon,s)/A_L -> 1/(2c_s).                                         (3)
```

Summing (3) gives `K_epsilon/A_L -> S/2`, and (1) proves the evidence
asymptotic.

It remains to identify the full joint law.  Except on the null line `x=0`,
use the Borel coordinate map

```text
(x,y) -> (s,r,w) = (sign x, log(1+x^2)/A_L, a(x)c(x)y/epsilon).
```

Its inverse is

```text
(s,r,w) -> (s sqrt(exp(A_L r)-1),
             epsilon w/[a(s sqrt(exp(A_L r)-1))c(s sqrt(exp(A_L r)-1))]).
```

The normal-coordinate Jacobian and the preceding substitutions give the
following exact probability density with respect to counting measure in `s`
and Lebesgue measure in `(r,w)`:

```text
p_epsilon(s,r,w) =
 A_L h(A_L r) phi(w)
 ---------------------------------------------------------------
 2 c(s sqrt(exp(A_L r)-1)) K_epsilon

 times exp(-d_epsilon(A_L r) w^2 /
           [2 c(s sqrt(exp(A_L r)-1))^2]),                               (4)
```

for `r>0`, where `phi` is the standard-normal density.  It integrates to
one because it is the pushforward of the normalized tilted law.

For fixed `0<r<1`, the signed `x` coordinate tends to the appropriate
infinity, `h(A_L r)->1`, and `d_epsilon(A_L r)->0`.  By (3), (4) tends to

```text
(1/(c_s S)) phi(w) = pi({s}) phi(w).
```

For fixed `r>1` and `w != 0`, `d_epsilon(A_Lr)->infinity`, so (4) tends to
zero.  The omitted sets `r in {0,1}` and `w=0` have reference measure zero.
Thus the densities converge almost everywhere to

`pi({s}) 1_(0,1)(r) phi(w)`, which is a probability density.  Scheffe's
lemma proves the stated total-variation convergence.

## Scope check

When `c_+ != c_-`, the sign weights are unequal, so replacing `pi` by a fair
sign distribution is false.  This proof uses only Borel measurability,
positive global bounds, and the two fixed positive tail limits.  It does not
prove a result for varying coefficients or general noncompact geometry.

## Reproduction target

The same proposition and proof are typeset in
`manuscript/r2_beta_phase/log_tail_critical_asymmetric_tails_standalone.tex`.
The build record is `R7_CRITICAL_ASYMMETRIC_TAILS_BUILD_REPLAY_20260914.md`.
