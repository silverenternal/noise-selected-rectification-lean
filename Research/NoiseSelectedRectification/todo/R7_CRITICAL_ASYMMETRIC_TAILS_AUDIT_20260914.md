# R7 critical asymmetric normal-coefficient tails: independent audit

Status: **passed for the exact fixed Borel-coefficient family.** This audit
checks `R7_CRITICAL_ASYMMETRIC_TAILS_20260914.md` and
`manuscript/r2_beta_phase/log_tail_critical_asymmetric_tails_standalone.tex`.
It establishes no priority, novelty, general noncompact-fibre, or
submission-readiness conclusion.

## Family and measurable reduction

The checked assumptions are that `c` is Borel, `0 < c0 <= c <= c1`, and has
the two positive, finite one-sided limits `c_+` and `c_-`. They make

```text
F_c(x,y) = exp(-x^2/2) sqrt(1+x^2) c(x) y
```

Borel, so the tilted Gaussian-product measure is defined. No derivative of
`c` is required. More precisely, for every fixed `x != 0`, make the ordinary
one-dimensional linear change `w = a(x)c(x)y/epsilon` in the `y` integral;
then apply Tonelli and the two smooth changes in `x`. This proves the density
formula for a Borel coefficient without invoking a two-dimensional
differentiable change-of-variables theorem. The excluded line `x = 0` has
zero tilted mass because the tilt is bounded there and the base Gaussian has
zero mass there.

Writing `t=x^2` and then `u=log(1+t)` on each sign half-line gives

```text
dx / sqrt(1+x^2) = h(u) du / 2,
h(u) = (1-exp(-u))^(-1/2),
epsilon^2/a(x)^2 = d_epsilon(u)
                  = exp(exp(u)-1-u-2L).
```

Consequently the normalizer is exactly

```text
Z^c(epsilon) = epsilon K_epsilon / sqrt(2 pi),
K_epsilon = sum_s integral_0^infinity
  h(u) / (2 sqrt(c(s sqrt(exp(u)-1))^2+d_epsilon(u))) du.
```

The factor `1/2` is present once on each signed branch. It comes from
`x=sqrt(t)` and persists in both the normalizer and the joint density; there
is no missing Gaussian normalization factor.

## Fixed-constant critical estimate and tail squeeze

For a fixed `b>0`, direct algebra gives

```text
H_(epsilon,b) = b^(-1) H_(epsilon/b,1).
```

The latter has cutoff `T_(L+log b)` because
`log(1/(epsilon/b))=L+log b`. The scalar critical proof used in the source
is valid: `h-1` is integrable on `(0,infinity)` (it is `O(u^(-1/2))` near
zero and `O(exp(-u))` at infinity), while the likelihood loss to the left of
the cutoff and the remainder to its right have geometric bounds in cutoff
distance. Thus

```text
H_(epsilon,b) = b^(-1) {A_(L+log b)+O_b(1)}
               = A_L/b+o(A_L).
```

The final equality is sound: the derivative of
`q(t)=t-log(1+t)` is `t/(1+t)`, which is uniformly bounded below in a
neighbourhood of its diverging root. Hence replacing `L` by the fixed shift
`L+log b` changes `T_L` by `O_b(1)` and `A_L=log(1+T_L)` by `o(A_L)`.

For a fixed sign `s`, delete a fixed `u`-head. Its contribution is uniformly
`O(1)`, using the positive global lower bound for `c` and local integrability
of `h`. On the remaining tail, the one-sided limit gives
`c_s-delta <= c(s sqrt(exp(u)-1)) <= c_s+delta`. Since
`b -> (b^2+d)^(-1/2)` decreases, the signed branch, including its `1/2`, is
squeezed between the corresponding fixed-constant integrals. Letting
`epsilon -> 0` and then `delta -> 0` yields

```text
K_(epsilon,s)/A_L -> 1/(2 c_s),
K_epsilon/A_L -> (c_+^(-1)+c_-^(-1))/2.
```

Therefore the claimed evidence coefficient is
`(c_+^(-1)+c_-^(-1))/(2 sqrt(2 pi))`. This also verifies that the two signs
need not carry equal asymptotic mass.

## Joint density, pointwise limit, and total variation

On `{-1,+1} x (0,infinity) x R`, equipped with counting times Lebesgue
measure, the preceding iterated substitutions give

```text
p_epsilon(s,r,w) =
 A_L h(A_L r) phi(w)
 ---------------------------------------------------------------
 2 c(s sqrt(exp(A_L r)-1)) K_epsilon

 times exp(-d_epsilon(A_L r) w^2 /
          (2 c(s sqrt(exp(A_L r)-1))^2)).
```

It is a probability density because it is the pushforward of the normalized
tilted law; integrating first in `w` recovers the checked normalizer identity.
For fixed `0<r<1`, the signed `x` coordinate tends to the relevant end and
the factors converge to

```text
(1/(c_s (c_+^(-1)+c_-^(-1)))) phi(w).
```

For fixed `r>1` and `w != 0`, the exponent parameter diverges and the density
converges to zero. The exceptional sets `r=0`, `r=1`, and `w=0` have zero
reference measure. Thus the almost-everywhere limit is

```text
pi({s}) 1_(0,1)(r) phi(w),
pi({s}) = c_s^(-1)/(c_+^(-1)+c_-^(-1)).
```

This limit integrates to one: summing the two sign weights gives one, and the
uniform and standard-normal factors are normalized. Scheffe's lemma applies
to these nonnegative probability densities on this sigma-finite reference
space and yields the stated total-variation convergence. No unproved
dominating function is needed for this final step.

## Boundary and replay

The reciprocal weight is forced by the signed normalizer asymptotics. In
particular, a fair-sign conclusion is generally false when `c_+ != c_-`.
The checked proof does not cover epsilon-dependent coefficients, nonpositive
or unbounded coefficients, missing one-sided limits, or a general geometric
model.

On 2026-09-14, this audit also replayed

```sh
cd manuscript/r2_beta_phase
pdflatex -interaction=nonstopmode -halt-on-error \
  log_tail_critical_asymmetric_tails_standalone.tex
pdflatex -interaction=nonstopmode -halt-on-error \
  log_tail_critical_asymmetric_tails_standalone.tex
```

Both commands exited successfully. The final log contains no `LaTeX Warning`,
`Undefined`, or fatal TeX diagnostic.

