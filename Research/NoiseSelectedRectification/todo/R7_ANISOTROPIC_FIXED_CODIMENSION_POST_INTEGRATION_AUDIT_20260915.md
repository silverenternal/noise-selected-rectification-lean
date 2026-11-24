# R7 anisotropic fixed-codimension post-integration audit

Status: **passed for the integrated normalizer/sign theorem at its stated
fixed-dimensional matrix scope.** No priority, originality, Q2, or submission
gate is changed.

## Superseded current-source scope

This audit applies to the earlier 16-page source that stated only the
anisotropic normalizer/sign theorem. The current 18-page source additionally
states the matrix cumulative-coordinate joint-TV theorem. Its integration
replay is
`R7_ANISOTROPIC_FIXED_CODIMENSION_JOINT_TV_INTEGRATION_REPLAY_20260915.md`;
an independent post-integration audit of that expanded source remains open.
The passed status above must not be transferred to the newly integrated joint
theorem.

The tenth input states only the audited normalizer and sign-ratio result.
Its exact Gaussian integration factors through `A^T A`, with the real
Jacobian weight `|det A|^(-1)`. The lower singular bound supplies the inner
deficit and the upper singular bound supplies the cumulative-mass floor;
both half-lines give the displayed cutoff replacement. The scalar
specialization `A=bI_d` recovers the prior theorem.

The main source has ten inputs (lines 56--65). A fresh double `pdflatex`
replay passed; `pdfinfo` reports 16 A4 pages with no encryption and
`pdffonts` reports embedded fonts. The final-log scan found no selected
diagnostic; its only literal `Error` occurrence is the `infwarerr` package
name. The integrated statement excludes dimensions varying with noise and
general noncompact fibres. The separately audited matrix joint-TV extension
is deliberately not claimed in this input.

R7 remains `priority_unverified` pending direct-source and provider gates.

## Earlier-source reconciliation

The anisotropic normalizer display is tagged `(34)` in the earlier source;
the same tag `(31)` remains correctly assigned to the scalar fixed-
codimension joint-density display.  The current source hashes are:

```text
4299bd0ee7e459de8e27bd2d0d399d4dfdeef0d5ddbb6aaa5572c8d21982f474  log_tail_main.tex
67ca4de53bc392f6757b1566de021d4174a9beb28d88d776a9b0e4bd54dd3031  log_tail_codimension_two_escape_extension.tex
9df28de8b7407859c654c44d278ca28609cc465e800b79a4dac1e21a854c81f1  log_tail_anisotropic_fixed_codimension_extension.tex
```

This reconciles the formula label and source identity after integration.  It
does not enlarge the audited theorem or affect the open priority and journal
gates.

## Fresh replay after reconciliation

From `manuscript/r2_beta_phase`, two consecutive commands

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
```

completed successfully on the reconciled three-source set.  `pdfinfo` reports
16 A4 pages and no encryption; `pdffonts` reports only embedded fonts.  The
final log has no undefined-reference, overfull-box, underfull-box, warning,
or error diagnostic.  The rebuilt PDF is:

```text
5d7f5234fdf8c3ec83fe52e490966e1375af7fb5536944acf817a94dc7046d22  log_tail_main.pdf
```

This is reproducibility evidence for the current manuscript source only.
