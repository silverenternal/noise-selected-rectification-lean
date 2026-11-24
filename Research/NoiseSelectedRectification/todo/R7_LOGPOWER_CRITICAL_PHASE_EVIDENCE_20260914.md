# R7 log-power critical phase evidence

Status: **conventional proof complete for the displayed explicit family;
priority unverified.**  This record audits the proof package
`manuscript/r2_beta_phase/log_tail_logpower_critical_phase_standalone.tex`.
It is not a statement about general noncompact fibres or arbitrary slowly
varying coefficients.

## Checked model and exact reduction

The checked coefficient is exactly

```text
a(x) = exp(-x^2/2) sqrt(1+x^2)
c_eta(x) = [log(e+x^2)]^eta
F_eta(x,y) = a(x)c_eta(x)y.
```

Integrating the Gaussian `y` coordinate produces

```text
Z_eta(epsilon) = epsilon K_L / sqrt(2 pi)
K_L = integral_0^infinity w_eta(t) D_L(t) dt
w_eta(t) = [t(1+t)]^(-1/2)[log(e+t)]^(-eta)
D_L(t) = [1 + exp(t - 2L - log(1+t)
                    - 2 eta log(log(e+t)))]^(-1/2).
```

The factor `-2 eta log(log(e+t))` is required by the squared normal
coefficient.  This verifies both the cutoff equation and the `2 eta`
coefficient in its expansion.

## Phase conclusions checked

For the large cutoff `T_L`, the scalar proof proves

```text
T_L = 2L + log(2L) + 2 eta log log(2L) + o(1).
```

It uses the literal cumulative mass

```text
H_eta(T) = integral_0^T w_eta(t) dt,
```

and proves `K_L/H_eta(T_L) -> 1` for `eta <= 1`; for `eta > 1`, it
uses integrability of `w_eta` and dominated convergence.  The resulting
normalizer constants are:

| range | verified scale |
|---|---|
| `eta < 1` | `epsilon (log T_L)^(1-eta) / ((1-eta) sqrt(2 pi))` |
| `eta = 1` | `epsilon log log T_L / sqrt(2 pi)` |
| `eta > 1` | `epsilon H_eta(infinity) / sqrt(2 pi)` |

Since `T_L/(2L)->1`, the middle row is exactly
`epsilon log log log(1/epsilon) / sqrt(2 pi)` at first order.

## Joint-law check

For `eta <= 1`, use the exact escape coordinate

```text
U_L = H_eta(X^2)/H_eta(T_L)
```

and `W_epsilon=F_eta/epsilon`.  After the signed `x^2` change and the
normal-coordinate change, the proof obtains the exact density

```text
[H_eta(T_L)/(2 K_L)] phi(z)
 exp(-exp(S_L(t_L(r))) z^2/2),
```

on `(sign, r, z)`.  The `c_eta` Jacobian cancels in this formula; retaining
an additional coefficient factor here would give the wrong uniform escape
law.  Pointwise limits below and above the cutoff, followed by Scheffe,
prove the stated fair-sign `Uniform(0,1) tensor N(0,1)` total-variation
limit.  At `eta=1`, `H_1(t)=log log(e+t)+O(1)`, so this is the normalized
triple-log coordinate up to its explicit finite-head correction.

For `eta > 1`, the transformed `(X,W_epsilon)` density is the integrable
limit density

```text
p_eta(x) phi(z),
p_eta(x) proportional to (1+x^2)^(-1/2)[log(e+x^2)]^(-eta),
```

times an exponential bounded by one that converges pointwise to one.
Bounded convergence normalizes it, and Scheffe proves TV convergence.

## Reproduction

The standalone file was compiled twice on 2026-09-14:

```sh
cd manuscript/r2_beta_phase
pdflatex -interaction=nonstopmode -halt-on-error \
  log_tail_logpower_critical_phase_standalone.tex
```

Both runs passed.  The generated PDF has three pages.  `git diff --check`
and a trailing-whitespace scan of the new TeX and Markdown files passed.

## Boundary

No source comparison has been performed for this particular log-power
refinement.  It therefore remains `priority_unverified` and must not be
described as first, novel, publication-ready, or an extension beyond the
explicit family proved above.
