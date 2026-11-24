# R7 log-power asymmetric-coefficient blueprint (2026-09-14)

Status: **conventional proof target, exact family only.** No novelty,
priority, general noncompact-fibre, or submission-readiness claim follows.

## Target

For

```text
F_(eta,c)(x,y) = exp(-x^2/2) sqrt(1+x^2) [log(e+x^2)]^eta c(x) y,
```

assume Borel `c`, global bounds `0<c0<=c<=c1`, and positive one-sided
limits `c(x)->c_s` as `x->s infinity`.  The existing log-power cutoff and
cumulative coordinate are retained literally.  The strengthened statement is:

```text
eta <= 1:
  Z/(epsilon H_eta(T_L)) -> (c_+^(-1)+c_-^(-1))/(2 sqrt(2*pi));
  (sign X, H_eta(X^2)/H_eta(T_L), F/epsilon) ->TV
    pi tensor Unif(0,1) tensor N(0,1),
  pi({s}) = c_s^(-1)/(c_+^(-1)+c_-^(-1)).

eta > 1:
  Z/epsilon -> B_(eta,c)/sqrt(2*pi);
  (X,F/epsilon) ->TV p_(eta,c) tensor N(0,1),
  p_(eta,c)(x) proportional to
    (sqrt(1+x^2)[log(e+x^2)]^eta c(x))^(-1).
```

## Finite proof DAG

| atom | checked obligation |
|---|---|
| A1 | Exact Gaussian fibre integral and signed `x^2` change of variables. |
| A2 | Fixed positive coefficient equals the unperturbed cutoff integral with `L` shifted by `log c`. |
| A3 | Tail squeeze gives each escape branch `H_eta(T_L)/(2c_s)(1+o(1))`. |
| A4 | Exact joint density converges a.e. to the reciprocal-weighted sign law; Scheffe gives TV. |
| A5 | In the integrable phase, bounded convergence and Scheffe give the direct weighted position law. |

The conventional proof source is
`manuscript/r2_beta_phase/log_tail_logpower_asymmetric_coefficient_standalone.tex`.

## Falsification test

The fair-sign conclusion is false when `c_+ != c_-`: A3 forces the sign
weights to be proportional to `1/c_s`.  The global lower bound is also
material.  For example, setting `c(x)=|x|` on `0<|x|<1` creates a local
`1/|x|` reciprocal factor and destroys the uniform fixed-head bound used in
A3.  This target therefore deliberately does not claim a result for merely
positive Borel coefficients.
