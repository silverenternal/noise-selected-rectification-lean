# R7 fixed arbitrary-codimension post-integration independent audit (2026-09-15)

Status: **passed for integration, mathematical scope, and reproducibility of
the displayed fixed-finite-dimensional Gaussian family.** It supplies no
priority, originality, Q2, or submission conclusion.

## Current-source statement audit

The ninth active input,
`manuscript/r2_beta_phase/log_tail_codimension_two_escape_extension.tex`, is
headed ``A fixed-codimension Gaussian escape family'' and is now referenced
by `sec:fixed-codimension`. It replaces the earlier codimension-two theorem
with a theorem for every fixed integer `d>=1`:

```text
X standard normal; Y standard N_d(0,I_d);
F_(d,b)(x,y)=exp(-x^2/(2d)) b_(s(x))(|x|) y;
0<c0<=b_s<=c1, Borel.
```

The text proves the exact `epsilon^d/sqrt(2 pi)` normalizer representation,
the `T_L=sqrt(2d log(1/epsilon))` cutoff, reciprocal-`d` cumulative sign
criterion, and clipped cumulative-coordinate/residual-coordinate joint-TV
bound `[d^2 c0^(-(d+2))+2]c1^d/T_L^2`.

Its proof uses `p=2/d` in the separately stated power-kernel proposition;
the argument only needs `p>0`, nonnegative measurable `h`, and the finite
error integrals. The transformed density, inner deficit
`d^2/(c0^(d+2)T)`, outer mass `2/T`, and finite-measure TV comparison agree
with `R7_FIXED_ARBITRARY_CODIMENSION_CRITICAL_GAUSSIAN_ESCAPE_INDEPENDENT_AUDIT_20260915.md`.

The paragraph ``The codimension-two member'' correctly specializes to `d=2`,
recovering `exp(-x^2/4)`, `T_L=2 sqrt(L)`, the
`epsilon^2 sqrt(L)` normalizer, and `(4/c0^4+2)c1^2/T_L^2`. The original
three-dimensional `(X,Y_1,Y_2)` family is therefore retained exactly.

The wrong-exponent paragraph correctly treats `exp(-gamma x^2)`: dominated
convergence applies below `gamma=1/(2d)`, while the stated Mills lower bound
above it defeats the critical scale. Thus `exp(-x^2/4)` is subcritical for
`d=1`, critical for `d=2`, and supercritical for `d>=3`.

## Scope and control-record audit

The abstract and opening scope distinguish the base two-dimensional
classification from the separate fixed-finite-codimension calculation. The
section excludes general noncompact fibres and dimensions varying with noise.
Its source paragraph limits Hwang, Bolthausen, and Hult--Lindskog to bounded
theorem-scope non-instantiation, without a priority, originality, Q2, or
submission claim.

`R7_MANUSCRIPT_CLAIM_LEDGER_20260914.md` correctly records the fixed-`d`
assumptions, the `d=2` specialization, and the restricted claim language.
`00_05_CURRENT_GATE_RECONCILIATION_20260914.md` retains R7 as
`priority_unverified`. This audit repairs the remaining Q2-matrix wording to
describe the fixed-finite-codimension input, rather than only codimension
two. No release gate is promoted.

## Isolated copied-input replay

An isolated complete copy of `manuscript/r2_beta_phase` was built twice in
`/tmp/r7_fixedcodim_audit.c99cUs` with

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
```

Both passes succeeded. The first pass had only the expected new-label
rereference warning; the second had no undefined citation/reference,
LaTeX-warning, overfull, underfull, or error diagnostic. The literal word
`Error` matched only TeX's `infwarerr` package name. `pdfinfo` reports 16 A4
pages, PDF 1.7, and no encryption; `pdffonts` reports every listed font
embedded. Rendered pages 9--12 were visually checked: the new section, both
theorem proofs, the `d=2` specialization, and the exponent boundary are
legible and non-overlapping.

The isolated-copy hashes after the label repair are

```text
a7615c7f00ff01109974d06e21859a62ebcfaad7aff3462d2c9daebae7e6176c  log_tail_main.tex
67ca4de53bc392f6757b1566de021d4174a9beb28d88d776a9b0e4bd54dd3031  log_tail_codimension_two_escape_extension.tex
2b72cdf7ecaacc404dc5cc3ea4451d629eef320360b8d004eeba11f768323991  log_tail_main.pdf
```

The standard directory was rebuilt twice from the same sources. Its current
PDF hash is

```text
fc8009f1e63abecc9988baf45312b632b17518e7149c1aafe2e32fb6254e7331  log_tail_main.pdf
```

The PDF bytes differ only because of normal build metadata; both outputs pass
the same page/font/log checks.

Disposition: integration is faithful at the stated fixed-`d` scope. R7
remains `priority_unverified`; direct comparator sufficiency, verified Q2
classification, and final release gates remain open.
