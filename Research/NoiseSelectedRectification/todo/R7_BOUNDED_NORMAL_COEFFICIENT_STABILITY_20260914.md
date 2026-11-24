# R7 bounded normal-coefficient stability atom

Status: **conventional proof complete for the stated supercritical fixed-
coefficient model; not a general-tail or priority result.**

## Exact model and statement

Fix `alpha > 1/2`, let `X,Y` be independent standard normal variables, and
write

```text
a_alpha(x) = exp(-x^2/2) (1+x^2)^alpha,
F_(alpha,c)(x,y) = a_alpha(x) c(x) y.
```

Here `c : R -> (0,infinity)` is Borel and has fixed constants
`0 < c_- <= c(x) <= c_+ < infinity`.  In particular this covers the requested
finite-tail subclass `c(x) -> c_infinity in (0,infinity)` as `|x| -> infinity`.
Let `P^c_(alpha,epsilon)` weight the Gaussian-product law by
`exp(-F_(alpha,c)^2/(2 epsilon^2))`.  Define

```text
B_(alpha,c) = integral_R (1+x^2)^(-alpha) / c(x) dx,
q_(alpha,c)(x) = (1+x^2)^(-alpha) / (c(x) B_(alpha,c)).
```

Then `B_(alpha,c)` is finite and positive, and

```text
Z^c_alpha(epsilon) / epsilon -> B_(alpha,c) / sqrt(2 pi),
(X, F_(alpha,c)(X,Y)/epsilon)
  ->_TV q_(alpha,c)(x) dx tensor N(0,1).
```

This identifies an essential effect of the perturbation: even when `c` tends
to a constant at infinity, the finite-`x` values of `c` change the limiting
position density.  Therefore retaining the unperturbed density `p_alpha`
would be false unless `c` is constant almost everywhere (or an equivalent
condition happens to make the two normalized weights agree).

## Proof certificate

The standalone source
`manuscript/r2_beta_phase/log_tail_bounded_coefficient_stability_standalone.tex`
contains the full proof.  With the fibre coordinate

```text
w = a_alpha(x)c(x)y / epsilon,
```

the unnormalized density is exactly

```text
epsilon B_(alpha,c) / sqrt(2 pi)
 * q_(alpha,c)(x) phi(w)
 * exp(-epsilon^2 w^2 / (2 a_alpha(x)^2 c(x)^2)).
```

The multiplier lies in `(0,1]` and converges pointwise to one.  Bounded
convergence under the fixed probability density `q_(alpha,c) phi` normalizes
the expression; Scheffe's lemma gives the displayed total-variation result.
The only integrability input is `alpha > 1/2` together with the positive lower
and upper bounds on `c`.

## Boundary and failed overclaims

The proof deliberately does not claim a perturbation theorem in the critical
or subcritical regimes.  The above method uses an integrable fixed base
density and so fails at `alpha <= 1/2`.  It also does not cover
epsilon-dependent `c`, coefficients losing their global positive lower bound,
or arbitrary noncompact fibres.

The hypothesis `c(x) -> c_infinity` is stronger than required here.  It does
not by itself make the unperturbed limiting density valid: changing `c` on a
bounded set is enough to change `q_(alpha,c)` while preserving its tail limit.
No novelty, firstness, general stability, or submission-readiness assertion
follows from this atom.

## Reproducible build

On 2026-09-14 the standalone source was compiled twice from
`manuscript/r2_beta_phase` with

```text
pdflatex -interaction=nonstopmode -halt-on-error \
  -output-directory /tmp/r7_coefficient_stability_clean_20260914 \
  log_tail_bounded_coefficient_stability_standalone.tex
```

The resulting PDF is two A4 pages.  Its final log has no `Overfull`,
`Underfull`, `Undefined`, `LaTeX Warning`, or TeX-error diagnostic.
`git diff --check` and a trailing-whitespace scan pass for the two files in
this atom.
