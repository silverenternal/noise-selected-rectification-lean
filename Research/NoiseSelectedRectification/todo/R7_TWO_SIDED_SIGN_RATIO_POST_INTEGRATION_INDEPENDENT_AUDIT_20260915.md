# Independent post-integration audit: R7 two-sided sign-ratio criterion (2026-09-15)

Status: **passed for the displayed exact-family proposition and current-source
integration; `priority_unverified`; not submission-ready.** This audit is
independent of the conventional proof and the prior integration replay. It
does not establish literature priority, firstness, Q2 rank or fit, a
joint-total-variation statement, or a theorem for general noncompact fibres.

## Inputs independently inspected

The audited source is
`manuscript/r2_beta_phase/log_tail_main.tex`, whose lines 53--60 input the
base section plus seven extensions, ending with
`log_tail_two_sided_sign_ratio_criterion_extension.tex`.  The latter defines
the only audited new proposition:

```text
eta <= 1;
c(x) = a_+(H_eta(x^2)) on x >= 0 and a_-(H_eta(x^2)) on x < 0;
0 < c0 <= a_s <= c1 < infinity;
A_s(M) = integral_0^M du/a_s(u).
```

It asserts only

```text
P_epsilon(X > 0) - A_+(M_L)/(A_+(M_L)+A_-(M_L)) -> 0,
```

and the resulting if-and-only-if criterion for convergence of this sign
marginal.  It expressly excludes a joint-TV criterion, `eta > 1`, arbitrary
coefficients, and general noncompact fibres.  These restrictions agree with
the conventional evidence and original independent mathematical audit in
`R7_ESCAPE_TWO_SIDED_SIGN_RATIO_CRITERION_EVIDENCE_20260914.md` and
`R7_ESCAPE_TWO_SIDED_SIGN_RATIO_CRITERION_INDEPENDENT_AUDIT_20260914.md`.

## Mathematical and comparison reconciliation

| check | result | independent finding |
| --- | --- | --- |
| Two-branch cutoff use | passed | The extension invokes the already-audited uniform-in-`d` replacement separately for `d_s(t)=a_s(H_eta(t))`. The fixed bounds give the common `o(M_L)` scale and `A_s(M_L) >= M_L/c1`, so the displayed quotient perturbation has a nonvanishing denominator at that scale. |
| Iff transfer | passed | The stated large-root branch has continuous, tail-surjective `L -> M_L`; thus an asymptotic along `M_L` transfers to all sufficiently large `M`, not merely a subsequence. |
| Separating example | passed | With `a_+=b` and `a_-=2b`, the exact identity `A_-=A_+/2` yields `R=2/3` for every positive `M`, while terminal alternating blocks make the individual reciprocal-Cesaro means oscillate. |
| Main-text scope | passed | The proposition page and the source comparison section contain no priority, firstness, Q2, or submission claim. The abstract says the theorem-level priority comparison is incomplete. |
| Drasin comparison | passed as bounded context only | `R7_TWO_SIDED_SIGN_RATIO_PRIMARY_COMPARISON_20260915.md`, checked against the retained theorem-page record in `R7_LOGPOWER_ASYMMETRIC_PRIMARY_COMPARATOR_20260914.md`, identifies Drasin's scalar convolution/translation-slow-variation theorems. The recovered material contains neither two independently varying branch masses nor a Gaussian likelihood or normalized sign law. This is a finite non-inclusion comparison, not an exhaustive screen or priority result. |

## Isolated reproduction and visual audit

An isolated copy of `manuscript/r2_beta_phase` was built in
`/tmp/r7_twosided_independent_XJK1WI` rather than from the working source.
The commands below each completed successfully, with the first build followed
by a second convergence build:

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
rg -n 'undefined|LaTeX Warning|Citation|Reference|Error|Overfull|Underfull|^!' log_tail_main.log
pdfinfo log_tail_main.pdf
pdffonts log_tail_main.pdf
```

The diagnostic scan had no matches. `pdfinfo` reports a 12-page A4 PDF and
`pdffonts` reports every listed Type 1 font embedded and subsetted. The
audited source hashes were:

```text
log_tail_main.tex                                   ad80701e2ef4a0de0f5f6cb8fa2fee6a295d400ac326e0af00f97b0148b64974
log_tail_two_sided_sign_ratio_criterion_extension.tex ed3cefa544cdd737ebb77c524b7a4e0ffc129a5edbf13bd973023b07f13bd436
```

The rebuilt PDF hash was
`9171e2f1d53675248a68f6f52ce073c7814cae5dbb5b2059a8c1d9706ca38141`.
PDF metadata can change this value across builds. Page 9 was rendered at 144
dpi and inspected: Proposition 8, equations (25)--(26), its proof, and the
block example are legible with no clipping, overlap, or page-break defect.

## Disposition

The scoped mathematical, bounded-comparison, integration, and reproducibility
records agree. The old one-sided replay remains historical evidence only; the
current active claim is the stronger but still restricted two-sided sign
criterion. The current R7 route remains `priority_unverified`; the sufficient
direct-comparator screen, provider-returned current Q2 classification, and
final publisher-format release audit remain open.
