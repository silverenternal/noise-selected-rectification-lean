# R7 codimension-two Gaussian escape post-integration replay (2026-09-15)

Status: **passed for source integration and reproducibility only.** This
record does not establish priority, originality, a general noncompact-fibre
theorem, Q2 classification, or submission readiness.

## Integrated source

manuscript/r2_beta_phase/log_tail_main.tex now inputs
log_tail_codimension_two_escape_extension.tex. The new self-contained section
states the exact three-dimensional Gaussian model, exact normalizer, cutoff
bounds, the corrected power-kernel replacement lemma, the reciprocal-square
sign-ratio iff, and its scope/source boundary.

The reusable lemma explicitly requires a nonnegative measurable weight, a
finite leading integral, and finite inner/outer error integrals. This is the
scope repair identified in
R7_CODIMENSION_TWO_GAUSSIAN_ESCAPE_INDEPENDENT_AUDIT_20260915.md. Its
application uses p=1, h=1, and a_s=b_s^2; it does not identify the new
reciprocal kernel with the earlier square-root (p=2) interface.

## Replay

From manuscript/r2_beta_phase, the following completed twice on 2026-09-15:

    pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
    pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex

The second log has no undefined-reference, LaTeX-warning, overfull, or
underfull diagnostic. pdfinfo reports a 14-page A4 PDF, version 1.7.
pdffonts reports every listed font embedded.

SHA-256 at replay:

    8fc4bf823f24327bf1763e44602eb63b0f12b0eeab120225c80b23a43838e6eb  log_tail_main.tex
    4959da0a4a3dbb668dab063ebd8a463aee4298f07b51c6b4c38c323fd05b960b  log_tail_codimension_two_escape_extension.tex
    fb1977b08d61034559d91735db5dccb739ea939e83803b0dc88569ce33b605fb  log_tail_main.pdf

## Boundary

This historical replay covered the exact normalizer and sign marginal. The
later integrated joint-TV theorem is replayed in
R7_CODIMENSION_TWO_ESCAPE_JOINT_TV_POST_INTEGRATION_REPLAY_20260915.md.
Neither replay asserts a general extension or a priority/submission
conclusion. The direct-source gate remains open and R7 remains
priority_unverified.
