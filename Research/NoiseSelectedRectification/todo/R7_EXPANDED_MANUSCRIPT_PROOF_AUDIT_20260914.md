# R7 expanded-manuscript independent proof audit

Status: **the two newly integrated propositions pass at their displayed
exact-model scope.** This is an adversarial audit of only
`manuscript/r2_beta_phase/log_tail_supercritical_microscopic_extension.tex`
and `manuscript/r2_beta_phase/log_tail_bounded_coefficient_stability_extension.tex`.
It does not establish novelty, priority, a general noncompact-fibre theorem,
or submission readiness. The primary-source gate remains controlling.

## Reproducible manuscript check

From `manuscript/r2_beta_phase`, the following was run independently on
2026-09-14:

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
rg -n 'undefined|LaTeX Warning|Citation|Reference|Error|Overfull|Underfull' \
  log_tail_main.log
```

Both TeX passes exited zero. The resulting `log_tail_main.pdf` has five pages
(215641 bytes), and the log scan had no matches. The active main file does
input both audited extensions after `log_tail_section.tex`.

## Supercritical microscopic proposition: passed

For fixed `alpha > 1/2`, define

```text
a_alpha(x) = exp(-x^2/2) (1+x^2)^alpha,
w = a_alpha(x)y/epsilon.
```

For each finite `x`, `a_alpha(x)>0`; hence this is a one-to-one measurable
fibre change of variable with `dy = epsilon dw/a_alpha(x)`. Writing
`phi(z)=(2*pi)^(-1/2) exp(-z^2/2)`, the complete transformed unnormalized
density is

```text
epsilon * B(1/2, alpha-1/2) / sqrt(2*pi)
  * p_alpha(x) * phi(w)
  * exp(-epsilon^2*w^2/(2*a_alpha(x)^2)).
```

The audit specifically checked the two Gaussian factors: `phi(x)/a_alpha(x)`
is `(2*pi)^(-1/2)(1+x^2)^(-alpha)`, while the remaining `phi(y)` and the
likelihood combine to `phi(w)` times the displayed residual multiplier.
Thus there is neither a missing Gaussian normalization nor a square-map
factor of two.

Because `alpha>1/2`, `p_alpha(x)phi(w)` is a probability density. Its
multiplier is Borel, belongs to `(0,1]`, and tends pointwise to one for every
finite `(x,w)`. Bounded convergence under that fixed probability measure
therefore proves that its integral `m_epsilon` tends to one. The normalized
pair density is exactly the base density times the multiplier divided by
`m_epsilon`; it converges almost everywhere to the base probability density.
Scheffe's lemma consequently gives total-variation convergence on the full
two-dimensional `(x,w)` space. This is precisely the stated law of
`(X,F_alpha(X,Y)/epsilon)`.

No step asserts a result for the unscaled pair `(X,Y)`, for `alpha <= 1/2`,
or for a general tail/coarea model. Those exclusions are mathematically
necessary and are respected by the proposition.

## Bounded positive-coefficient proposition: passed

For Borel `c` with `0<c_-<=c(x)<=c_+<infinity`, set

```text
w = a_alpha(x)c(x)y/epsilon,
B_(alpha,c) = integral (1+x^2)^(-alpha)/c(x) dx.
```

The bounds on `c` and `alpha>1/2` imply `0<B_(alpha,c)<infinity`. Positivity
and Borel measurability make the fibre map and its inverse Borel, so the
fibrewise substitution is valid by Tonelli for the nonnegative density. Its
Jacobian is `epsilon/(a_alpha(x)c(x))`, and direct multiplication gives

```text
epsilon * B_(alpha,c) / sqrt(2*pi)
  * q_(alpha,c)(x) * phi(w)
  * exp(-epsilon^2*w^2/(2*a_alpha(x)^2*c(x)^2)).
```

The exact reweighting by `1/c(x)` in `q_(alpha,c)` is required and is present.
The coefficient bounds are used only to make the stated normalizer finite and
positive; no unjustified continuity or differentiability of `c` is used.

Under the fixed base probability density `q_(alpha,c)(x)phi(w)`, the final
multiplier again is Borel, in `(0,1]`, and pointwise converges to one. Bounded
convergence gives its normalizer tending to one. Integrating the
unnormalized density yields the displayed evidence constant, and the a.e.
convergence of normalized probability densities supplies every premise of
Scheffe's lemma. The asserted joint total-variation conclusion follows.

The written boundary correctly excludes epsilon-dependent coefficients,
degeneration or unboundedness of `c`, critical/subcritical tails, and general
noncompact fibres. In particular, it does not confuse bounded Borel
coefficient stability in this explicit product family with a smooth regular
fibre stability theorem.

## Scope and traceability finding

The active abstract and each proposition confine the claims to their stated
fixed model and make no firstness claim. Existing literature records do not
provide a theorem-level comparison for either new joint-TV conclusion, so
their priority remains `unverified`.

There is one nonmathematical manuscript-traceability defect: lines 1--2 of
`log_tail_supercritical_microscopic_extension.tex` still say that the file is
"intentionally not included" by `log_tail_main.tex`, whereas the active main
file now includes it. This stale comment does not alter the proposition or
its proof, but it should be removed or updated before external release so the
source accurately describes the compiled artifact. This audit does not edit
the manuscript or execution ledger.

## Disposition

Both new propositions are **passed** as conventional proofs for their exact,
explicit Gaussian product models. They do not promote R7 beyond
`priority_unverified`, do not establish a novel theorem, and do not close the
submission gate.
