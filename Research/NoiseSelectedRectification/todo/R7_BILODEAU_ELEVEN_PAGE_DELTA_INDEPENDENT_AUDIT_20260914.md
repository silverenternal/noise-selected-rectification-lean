# R7 Bilodeau eleven-page delta independent audit (2026-09-14)

Status: **passed as a bounded independent audit of the current Bilodeau--Tang--
Stringer comparison integration and the resulting eleven-page R7 source.**
This verifies the displayed source, its reproducible build, and the stated
comparison boundary.  It does not establish mathematical priority, novelty,
Q2 status, journal fit, publisher compliance, or submission readiness.

## Frozen object and reproduction

The audited object is
`manuscript/r2_beta_phase/log_tail_main.tex`, whose current SHA-256 is

```text
3175cbb8bbf9032f3d57e281864e1fdd021e9bc55cedd8ce487e01fb7468788a
```

It has exactly these eight inputs, in the current order:

1. `log_tail_section.tex`;
2. `log_tail_supercritical_microscopic_extension.tex`;
3. `log_tail_bounded_coefficient_stability_extension.tex`;
4. `log_tail_critical_asymmetric_tails_extension.tex`;
5. `log_tail_logpower_critical_phase_extension.tex`;
6. `log_tail_logpower_asymmetric_coefficient_extension.tex`;
7. `log_tail_coefficient_oscillation_boundary_extension.tex`; and
8. `log_tail_sign_cesaro_criterion_extension.tex`.

Their SHA-256 values agree respectively with the eight values frozen in
`R7_EIGHT_INPUT_RELEASE_LEVEL_INDEPENDENT_AUDIT_20260914.md`; hence the
Bilodeau insertion did not change any proof input or the seven-claim mapping
in `R7_MANUSCRIPT_CLAIM_LEDGER_20260914.md`.

From `manuscript/r2_beta_phase`, this audit ran twice:

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
rg -n '(LaTeX Warning|Undefined|Overfull|Underfull|Citation|Reference|^!|Error)' \
  log_tail_main.log
pdfinfo log_tail_main.pdf
pdffonts log_tail_main.pdf
sha256sum log_tail_main.tex log_tail_main.pdf
pdftoppm -r 150 -png log_tail_main.pdf /tmp/r7_bilodeau_delta_render_20260914/page
git diff --check
```

Both TeX passes exited zero.  The diagnostic scan had no matches.  The
resulting PDF is eleven A4 pages, 255483 bytes, with replay-instance SHA-256

```text
1f4ff308eeafc85745e8a1706a31380b8e20e74c206122d0027930a14e7e50e6
```

All reported fonts are embedded and subsetted.  The 150-dpi rendering was
checked on the opening page, the comparison page, and the final references
page; no blank page, clipping, overlap, missing glyph, or unreadable
comparison/reference text was found.  PDF hashes may vary across TeX runs
because build metadata is embedded; the source hash is the stable identity.

## Primary-comparison fidelity

The new prose in `log_tail_main.tex` cites the bibliography item
`BilodeauTangStringer2023` with the author names, title, journal, year,
article number, and DOI recorded in
`R7_BILODEAU_TANG_STRINGER_2023_UNBOUNDED_LATENT_COMPARATOR_20260914.md`.
Its mathematical scope also agrees with the checked theorem pages in that
record:

| Current manuscript statement | Checked source-record support | Audit result |
| --- | --- | --- |
| The Gamma random-effects example integrates a latent variable over `(0,infinity)`. | Proposition 3.6 / Theorem 3.7 and the scope table record the positive unbounded Gamma latent domain. | pass |
| The compared theorems use a fixed finite nondegenerate mode and a fixed-neighbourhood exterior order-`n` gap. | Assumptions 2--3 and Appendix D.2 record local positive Hessian control about a fixed finite center and global separation outside its fixed ball. | pass, as a compressed scope summary |
| Those assumptions exclude R7's flat noncompact zero fibre and escaping leading mass. | The source record makes exactly this hypothesis-to-feature comparison, without claiming an all-literature negative. | pass |
| The conclusions are scalar Laplace relative-error results rather than an escaped-coordinate TV law. | Theorem 2.1 / Theorem 3.7 are recorded as scalar marginal-likelihood relative-error results. | pass |

The prose neither says that unbounded integration is itself new nor treats it
as an R7 inclusion.  It labels the comparison bounded and explicitly declines
a priority statement.  This is faithful to the primary-comparator record's
stated boundary: one readable source row has been checked, while the search
is not complete.

## Claim and release-language control

The active source remains an eight-input manuscript with seven ledger claim
rows: three-regime classification, supercritical microscopic law, bounded
coefficient stability, asymmetric critical tails, log-power/asymmetric
coefficient classification, oscillation boundary, and one-sided reciprocal
Cesaro criterion.  No proof input, claim assumption, conclusion, or audit
mapping changed in this delta.

The abstract, source-comparison section, and reproducibility section retain
the necessary restrictions: they state an explicit two-dimensional Gaussian
family only; exclude general noncompact-fibre and NSR-S claims; say that
theorem-level priority comparison remains incomplete; and list primary-table,
verified-Q2, and publisher-format work as open release gates.  A source scan
found no active use of `novel`, `first`, `new theorem`, `submission-ready`,
or `Q2-ready` as a claim.

## Decision

The Bilodeau delta is **passed** for faithful bounded comparator integration,
unchanged eight-input/seven-claim traceability, and current eleven-page build
quality.  The route remains **`priority_unverified`** and is **not
submission-ready** until the primary theorem-level screen, verified current
Q2 provider evidence, and publisher-format review are actually completed.
