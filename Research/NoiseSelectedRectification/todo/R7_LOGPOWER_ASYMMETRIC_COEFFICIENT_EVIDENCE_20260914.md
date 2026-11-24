# R7 log-power asymmetric-coefficient evidence (2026-09-14)

Status: **conventional proof complete for the displayed exact family;
priority unverified.**

The complete proof is
`manuscript/r2_beta_phase/log_tail_logpower_asymmetric_coefficient_standalone.tex`.
It combines, in one theorem, the log-power phase transition and two distinct
positive tail constants for a bounded Borel normal coefficient.

For `eta<=1`, the exact normalizer reduction is

```text
Z_(eta,c)(epsilon) = epsilon K_L^c / sqrt(2*pi),
K_L^c = sum_s 1/2 integral w_eta(t)/sqrt(c(s sqrt(t))^2+exp(S_L(t))) dt.
```

The fixed coefficient comparison shifts `L` by `log c`.  Since its cutoff
moves only by `O(1)`, the divergent cumulative mass is unchanged at relative
scale.  Tail squeezing separately on each sign yields

```text
K_L^c / H_eta(T_L) -> (c_+^(-1)+c_-^(-1))/2.
```

Thus `eta<1` and `eta=1` inherit the prior log-power normalizer scales with
this exact reciprocal-tail multiplier.  The exact transformed density in the
existing cumulative coordinate has the a.e. limit

```text
[c_s^(-1)/(c_+^(-1)+c_-^(-1))] 1_(0,1)(r) phi(z),
```

so Scheffe proves joint total variation.  For `eta>1`, the new finite limit
density has position factor

```text
(sqrt(1+x^2) [log(e+x^2)]^eta c(x))^(-1),
```

and bounded convergence plus Scheffe prove the stated TV law.

This proof is restricted to a fixed Borel coefficient bounded above and away
from zero with positive one-sided limits.  It does not establish novelty,
priority, a general slowly varying result, or a general noncompact-fibre
theorem.

## Reproduction

On 2026-09-14 the standalone source was compiled twice with:

```sh
mkdir -p /tmp/nsr_r7_logpower_asymmetric
cd manuscript/r2_beta_phase
pdflatex -interaction=nonstopmode -halt-on-error \
  -output-directory /tmp/nsr_r7_logpower_asymmetric \
  log_tail_logpower_asymmetric_coefficient_standalone.tex
```

Both runs exited zero.  The resulting A4 PDF has two pages.  Its log has no
`LaTeX Warning`, undefined-reference, overfull, underfull, or fatal
diagnostic; rendered-page inspection found no clipping or overlap.  A final
`git diff --check` also passed.
