# R7 Bolthausen eleven-page delta independent audit (2026-09-14)

Status: **passed for the frozen eleven-page, eight-input manuscript source and
its bounded Bolthausen comparison integration.** This is a release-delta
audit only. It does not establish mathematical priority, originality, a Q2
classification, journal fit, submission readiness, or a theorem beyond the
displayed exact Gaussian families.

## Frozen object and replay

The audited source is
`manuscript/r2_beta_phase/log_tail_main.tex`, SHA-256

```text
08ecd6087d23db75b42a04f2e28d4a087d3b164552caeed32d56a19e9f2a7d79
```

It has exactly the following eight inputs, in source order:

1. `log_tail_section.tex`;
2. `log_tail_supercritical_microscopic_extension.tex`;
3. `log_tail_bounded_coefficient_stability_extension.tex`;
4. `log_tail_critical_asymmetric_tails_extension.tex`;
5. `log_tail_logpower_critical_phase_extension.tex`;
6. `log_tail_logpower_asymmetric_coefficient_extension.tex`;
7. `log_tail_coefficient_oscillation_boundary_extension.tex`; and
8. `log_tail_sign_cesaro_criterion_extension.tex`.

The source and input hashes agree with the frozen identity in
`R7_BOLTHAUSEN_PRIMARY_COMPARISON_MANUSCRIPT_REPLAY_20260914.md`. From
`manuscript/r2_beta_phase`, this audit ran twice:

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
rg -n '(LaTeX Warning|Undefined|Overfull|Underfull|Citation|Reference|^!|Error)' \
  log_tail_main.log
pdfinfo log_tail_main.pdf
pdffonts log_tail_main.pdf
sha256sum log_tail_main.pdf
pdftoppm -r 150 -png log_tail_main.pdf /tmp/r7_bolthausen_delta_render/page
```

Both TeX passes exited zero. The diagnostic scan had no match. The resulting
PDF is an eleven-page A4 document, with replay-instance SHA-256

```text
716e6c6b24d849dd7e6ea9a82b0817fc95de8c9be6c99c31f45345fb32a8d49a
```

All reported fonts are embedded/subsetted. The complete 150-dpi page set and
contact sheet were checked: no blank page, clipping, overlap, or missing glyph
was observed. `git diff --check` also passed. The PDF hash is only
replay-instance evidence because pdfTeX embeds build metadata; the source hash
above identifies this audit's source.

## Bolthausen comparison delta

The newly integrated paragraph at `log_tail_main.tex` lines 100--108 cites
`Bolthausen1987` and confines its assertion to the theorem actually recorded
in `R7_BOLTHAUSEN_1987_COMPACT_MANIFOLD_NORMALIZED_COMPARATOR_20260914.md`:

| Audited manuscript statement | Checked comparator record | result |
| --- | --- | --- |
| Section 6 has a compact maximizing set and gives ordinary weak convergence to a law supported there. | The record identifies Section 6 and Theorem (6.3), with compact `M` and a weak limiting tilted law on `M`. | faithful |
| It does not state an unbounded zero fibre, normal coercivity loss only at infinity, an escape coordinate, or a TV law. | The page-level table records these features as not supplied by the checked compact/tight result. | faithful |
| The comparison is limited to displayed scope and does not establish priority. | The comparator expressly makes no search-completeness, priority, novelty, or readiness conclusion. | faithful |

The bibliography identity is also consistent with the recovered primary record:
E. Bolthausen, *Laplace Approximations for Sums of Independent Random Vectors.
Part II. Degenerate Maxima and Manifolds of Maxima*, *Probability Theory and
Related Fields* 76 (1987), 167--206, DOI `10.1007/BF00319983`.

## Claim-map preservation

`R7_MANUSCRIPT_CLAIM_LEDGER_20260914.md` continues to inventory seven scoped
claim rows across the eight inputs. This audit rechecked the map:

| ledger claim | active input(s) | independently audited record | result |
| --- | --- | --- | --- |
| Three-regime exact classification | `log_tail_section.tex` | `R7_LOG_TAIL_MANUSCRIPT_PROOF_AUDIT_20260914.md` | matched |
| Supercritical microscopic normal law | `log_tail_supercritical_microscopic_extension.tex` | `R7_LOG_TAIL_SUPERCRITICAL_MICROSCOPIC_TV_AUDIT_20260914.md` | matched |
| Bounded positive normal-coefficient stability | `log_tail_bounded_coefficient_stability_extension.tex` | `R7_BOUNDED_NORMAL_COEFFICIENT_STABILITY_AUDIT_20260914.md` | matched |
| Critical asymmetric-tail stability | `log_tail_critical_asymmetric_tails_extension.tex` | `R7_CRITICAL_ASYMMETRIC_TAILS_AUDIT_20260914.md` | matched |
| Log-power phase and asymmetric-coefficient classification | the two `logpower_*_extension.tex` inputs | `R7_LOGPOWER_CRITICAL_PHASE_AUDIT_20260914.md`; `R7_LOGPOWER_ASYMMETRIC_COEFFICIENT_AUDIT_20260914.md` | matched |
| Bounded oscillation boundary | `log_tail_coefficient_oscillation_boundary_extension.tex` | `R7_ESCAPE_COEFFICIENT_OSCILLATION_INDEPENDENT_AUDIT_20260914.md` | matched, fixed counterexample only |
| One-sided reciprocal Cesaro criterion | `log_tail_sign_cesaro_criterion_extension.tex` | `R7_ESCAPE_SIGN_CESARO_CRITERION_INDEPENDENT_AUDIT_20260914.md` | matched, sign marginal only |

No component was added, removed, or broadened by the comparison delta. In
particular, the last two rows do not become general tail criteria, and none of
the seven rows becomes a result about arbitrary noncompact fibres or NSR-S
posteriors.

## Priority and release language

The abstract says the theorem-level priority comparison remains incomplete and
makes no firstness or submission claim. The primary-source section says the
Bolthausen comparison does not establish priority. The reproducibility section
keeps the primary-theorem screen, verified Q2 fit record, and publisher-format
review as open release gates. A source scan found no unsupported claim of
novelty, firstness, submission readiness, or Q2 readiness.

The resulting route status remains `priority_unverified`. This audit found no
delta defect requiring a manuscript correction. It deliberately makes no
shared execution-ledger or readiness-matrix edit.
