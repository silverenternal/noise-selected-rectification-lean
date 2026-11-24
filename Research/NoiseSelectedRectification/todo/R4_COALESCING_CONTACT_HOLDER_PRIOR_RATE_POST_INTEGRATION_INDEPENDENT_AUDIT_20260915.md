# R4 Holder-prior post-integration independent audit

Status: **passed for the displayed scalar theorem and source
reproducibility; `priority_unverified`.**

This audit independently checks the Holder-rate revision now integrated in
`manuscript/r4_coalescing_contact/main.tex` against
`R4_COALESCING_CONTACT_HOLDER_PRIOR_RATE_EVIDENCE_20260915.md` and its
pre-integration audit.  It verifies only the theorem wording, proof,
continuity-only boundary, and copied-input source replay.  It does not make a
priority, Q2, or submission claim.

## Statement and proof correspondence

The audited source has SHA-256

```text
7c2bbdfd6bfa4572201c980d1a6ceca14003ccb6ee9eb01b899ec711e30d6d0d
```

At source lines 83--102, Theorem `thm:transition` retains the bounded,
nonnegative, continuous scalar-prior hypotheses and adds exactly one
quantitative assumption: for `0<alpha<=1`, `rho` is **globally**
`alpha`-Holder.  It asserts `O_K(delta_epsilon^alpha)` for the compact
evidence and normalized-TV convergences, with global Lipschitz regularity as
the `alpha=1` special case.  It makes no local-Holder, noncompact-parameter,
or arbitrary-modulus rate claim.

The source proof uses the same compact envelope

```text
g_L(y) = 1_{abs(y)<2L} + exp(-2^(-2n-1) abs(y)^(2p))
```

as the audited atom.  The global Holder estimate produces
`A_alpha delta_epsilon^alpha integral |y|^alpha g_L`, which is finite.  The
unchanged lower normalizer `A>=rho(0)b_K/2` and the normalization inequality
`||f/A-g/B||_1<=2||f-g||_1/A` yield the asserted TV rate.  This matches H1
and H2 asymptotically.  The manuscript appropriately does not print the
optional explicit H1/H2 constants.

## Continuity-only boundary

The inserted Remark 2 now gives the requisite explicit construction: add
`psi(x)/log(e/abs(x))` away from zero, with `psi>=0`, equal to one on
`abs(x)<=e^(-2)`, and supported in `abs(x)<e^(-1)`, assigning `rho(0)` at
zero.  The support keeps the logarithm positive, and the nonnegative
increment makes the full evidence error nonnegative.  For sufficiently small
`delta_epsilon`, the fixed interval `1<=abs(y)<=2` yields a positive constant
times `1/log(e/delta_epsilon)`.  Hence the displayed rejection of a universal
power rate under bare continuity is valid.  It does not assert that every
continuous prior has this slow rate.

## Isolated source replay

An isolated directory containing only a copied `main.tex` was built twice:

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The final PDF SHA-256 was

```text
d9f455dc66824ebfda8457eafa3373713252e8cf3f8ccd0298dbe7b92f567b82
```

The final log had no `LaTeX Warning`, undefined reference/citation,
overfull/underfull box, `LaTeX Error`, or TeX error-marker match.  `pdfinfo`
reports five A4 pages and no encryption.  `pdffonts` reports all fifteen
fonts embedded.  Text extraction of page 2 shows the Holder theorem clause,
the `alpha`-moment proof, and the complete continuity-only remark without a
truncated display.

## Disposition

The integrated revision faithfully represents the audited scalar atom and
reproduces cleanly.  The direct comparator, originality, dated Q2-provider,
and final submission gates are unchanged.  R4 remains `priority_unverified`.
