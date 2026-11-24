# R7 critical bounded normal-coefficient stability: independent audit

Status: **passed for the exact fixed Borel-coefficient family.**  This audit
checks the conventional argument in
`manuscript/r2_beta_phase/log_tail_critical_coefficient_stability_standalone.tex`.
It establishes neither a priority claim nor a result beyond that stated
family.

## Checked assumptions and measurability

Let `c` be Borel, positive, globally bounded above and away from zero, with
the common two-sided limit `c_infinity`.  Then `F_c(x,y)=a(x)c(x)y` is Borel.
Away from the null line `x=0`, the coordinate map

```text
(x,y) -> (sign x, log(1+x^2)/A_L, a(x)c(x)y/epsilon)
```

and its inverse

```text
(s,r,w) -> (s sqrt(exp(A_L r)-1),
             epsilon w/(a(s sqrt(exp(A_L r)-1))c(s sqrt(exp(A_L r)-1))))
```

are Borel.  Tonelli followed by the one-dimensional linear substitution in
`y` is therefore legitimate for a Borel coefficient; no differentiability of
`c` is used.  The omitted line has zero mass under the tilted Gaussian law.

## Jacobian and normalizer

Starting from the product-standard-Gaussian density, integration in `y`
gives the `x` density multiplier

```text
epsilon / sqrt(epsilon^2 + a(x)^2 c(x)^2).
```

On either sign half-line, use `t=x^2`, then `u=log(1+t)`.  Since

```text
dx = dt/(2 sqrt(t)),
a(x)^2 = exp(-t)(1+t),
dt/(sqrt(t(1+t))) = (1-exp(-u))^(-1/2) du,
epsilon^2/a(s sqrt(exp(u)-1))^2
  = exp(exp(u)-1-u-2L),
```

the exact formula is

```text
Z^c(epsilon) = epsilon/sqrt(2 pi) K_epsilon,
K_epsilon = sum_s integral_0^infinity
  h(u)/(2 sqrt(c(s sqrt(exp(u)-1))^2+d_epsilon(u))) du.
```

This agrees with equation (6), including its factor `1/2` per sign.  There
is no missing Gaussian constant or Jacobian factor.

## Constant coefficient and tail squeeze

For a fixed `b>0`, division inside the square root gives

```text
H_(epsilon,b) = b^(-1) H_(epsilon/b,1).
```

Here `log(1/(epsilon/b))=L+log b`, so its cutoff equation is exactly the
one with `L+log b`.  The critical inner-loss and outer-tail bounds give
`H_(epsilon/b,1)=A_(L+log b)+O_b(1)`.  The roots for `L` and `L+log b`
differ by `O_b(1)`, because `q'(t)=t/(1+t)` is bounded below away from zero
near the diverging cutoff.  Hence

```text
H_(epsilon,b) = A_L/b + o(A_L).
```

For each fixed tail threshold `U`, the contribution of `u<U` is uniformly
`O_U(1)`: use `c>=c_-` and the local integrability of `h`.  On `u>=U`, the
common two-sided limit places each sign's coefficient between
`c_infinity-delta` and `c_infinity+delta`.  Monotonicity of
`(b^2+d)^(-1/2)`, together with the preceding identity and the factor one
half per sign, yields

```text
1/(c_infinity+delta) <= liminf K_epsilon/A_L
 <= limsup K_epsilon/A_L <= 1/(c_infinity-delta).
```

Letting `delta` decrease to zero proves `K_epsilon/A_L -> 1/c_infinity`.
Thus the normalizer coefficient in the stated proposition is correct.

## Joint density and Scheffe step

With `w=a(x)c(x)y/epsilon`, the `y` Jacobian is
`epsilon/(a(x)c(x))`.  Combining it with the `x` transformation and then
`u=A_L r` yields

```text
p_epsilon(s,r,w)
 = A_L h(A_L r)/(2 c(s sqrt(exp(A_L r)-1)) K_epsilon)
   phi(w) exp(-d_epsilon(A_L r) w^2 /
                (2 c(s sqrt(exp(A_L r)-1))^2)).
```

This is equation (9).  Its integral is one because it is the Borel
pushforward of the normalized tilted law; it can also be checked by the
same Gaussian integral used for the normalizer.  For `0<r<1`, the exponent
parameter tends to zero and the prefactor tends to `1/2`.  For `r>1` and
`w != 0`, it tends to infinity, so the density tends to zero.  The excluded
sets `r in {0,1}` and `w=0` have reference measure zero.  The limiting
density

```text
(1/2) 1_(0,1)(r) phi(w)
```

is a probability density on counting measure in the sign coordinate times
Lebesgue measure in `(r,w)`.  Scheffe's lemma consequently proves precisely
the asserted total-variation convergence.

## Result and scope

All requested algebraic, density, tail, and measurability checks pass.  The
argument materially uses a single common tail limit: unequal one-sided
limits instead give reciprocal-coefficient sign weights.  It does not
address epsilon-dependent coefficients, coefficients outside the positive
bounded class, general noncompact fibres, source priority, or
submission-readiness.

## Reproduction

On 2026-09-14 the standalone package was compiled twice with

```sh
cd manuscript/r2_beta_phase
pdflatex -interaction=nonstopmode -halt-on-error \
  log_tail_critical_coefficient_stability_standalone.tex
```

The second run produced a two-page PDF with no LaTeX errors or unresolved
references.
