# R7 current seven-page manuscript replay (2026-09-14)

Status: **passed current-source build and scope replay; not a priority or
submission gate.** This replaces neither the mathematical proof audit nor the
primary-source comparison. It identifies the current active source revision,
whose five extension inputs supersede earlier four-page build records.

Supersession note (2026-09-14): the active manuscript subsequently gained the
log-power asymmetric-coefficient extension. This seven-page replay remains
valid for its hashed revision only; use
`R7_LOGPOWER_ASYMMETRIC_COEFFICIENT_MANUSCRIPT_REPLAY_20260914.md` for the
current nine-page source.

## Active source boundary

The compiled entry point is
`manuscript/r2_beta_phase/log_tail_main.tex` (SHA-256
`7a4f7c4af951a94ddab5962092aefc723e98475ffe23e08942ab7ac9256dff9f`). It
inputs the exact three-regime proof together with four active extensions:

| Input | SHA-256 |
| --- | --- |
| `log_tail_section.tex` | `9bcb4a5bd8ecf2c91fed8c030c3dfa601aa88b04053f3155893b469bc8cb1f64` |
| `log_tail_supercritical_microscopic_extension.tex` | `aa4fa91c8f08c3e3f459da749ad76ef893a066627e145087b653a44842b032fa` |
| `log_tail_bounded_coefficient_stability_extension.tex` | `12349ef085e2b444c9f5cd893a3380aaf463dbb4d85df42f276298823959b3d2` |
| `log_tail_critical_asymmetric_tails_extension.tex` | `850dc82d602ae0dcc5d23dac0a19158eb1f2384a25ba51bdd652d5a9e160d1b0` |
| `log_tail_logpower_critical_phase_extension.tex` | `5470e118e951bb9db4bb36276c1f7612c2b30231eb3f289c8d3e15c0094b6a96` |

The claim-to-audit mapping for these inputs is maintained in
`R7_MANUSCRIPT_CLAIM_LEDGER_20260914.md`. This replay verifies that the
currently assembled source, rather than an earlier shorter revision, builds.

## Reproducibility

From `manuscript/r2_beta_phase`, the following completed twice with exit zero:

```text
pdflatex -interaction=nonstopmode -halt-on-error \
  -output-directory /tmp/nsr_r7_release_20260914 log_tail_main.tex
```

The resulting PDF has SHA-256
`2ab83614ce822953f9eecb58eb3e14497cdf98125e259b88be2eaecb18643424`.
`pdfinfo` reports title *Escape Classifications for a Noncompact Gaussian
Small-Noise Family*, seven A4 pages, and PDF 1.7. A scan of the second-pass
log for `Warning`, `Undefined`, `Overfull`, `Underfull`, `LaTeX Error`, and
TeX error markers is empty.

`pdftotext` confirms the assembled PDF retains the release boundaries:

```text
The theorem-level priority comparison is still incomplete, so this draft
makes no firstness or submission claim.

This draft proves only the resulting exact two-dimensional Gaussian
classification. It does not state a theorem for general noncompact fibres,
general logarithmic tails, or NSR-S posteriors.
```

The seven pages were also rendered at 150 dpi with `pdftoppm` and inspected
as a contact sheet. The title/abstract, all displayed formulae, section
transitions, and reference block are legible; no clipping, overlap, missing
glyph, or black-square rendering defect was observed. The final bibliography
page has expected unused lower-page space, not an overflow or truncation.

## Disposition

The earlier four-page replay records remain valid only for their then-current
source revisions. This seven-page build establishes source reproducibility
for the present R7 draft. It does not prove the analytic statements anew,
complete the direct-comparator search, verify Q2 rank/fit, establish
originality or firstness, or permit `submission_ready`; R7 remains
`priority_unverified`.
