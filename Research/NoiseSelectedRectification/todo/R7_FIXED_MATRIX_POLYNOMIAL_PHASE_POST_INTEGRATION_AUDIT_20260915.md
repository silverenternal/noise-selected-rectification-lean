# Post-integration audit: R7 fixed-matrix polynomial phase law (2026-09-15)

Status: **passed for the current fixed finite-dimensional,
fixed-invertible-matrix Gaussian manuscript integration.** This audit checks
the current assembled manuscript input
`manuscript/r2_beta_phase/log_tail_fixed_matrix_polynomial_phase_extension.tex`
against `R7_FIXED_MATRIX_POLYNOMIAL_PHASE_EVIDENCE_20260915.md` and
`R7_FIXED_MATRIX_POLYNOMIAL_PHASE_INDEPENDENT_AUDIT_20260915.md`. It does not
make a priority, novelty, Q2, or submission claim.

## Historical failed attempt and repair

The first version examined by this audit failed because source line 12 read

```tex
F(x,y)=e^{-x^2/(2d)}(1+x^2)^\beta Ay,qquad q=d\beta.
```

TeX accepted `,qquad` as italic letters and the old PDF visibly rendered
`Ay, qquadq = d beta`. The current source was repaired to
`,\qquad q=d\beta`, and the repaired assembled PDF contains neither literal
`qquad` nor `qquadq` in its extracted text. The theorem definition now agrees
with the evidence and independent audit.

The active main source has twelve `\\input` lines, including the matrix
extension at line 67. At this audit point `05_execution_ledger.md` still
labels the atom ``pending independent audit'' and ``not integrated'', while
`R7_MANUSCRIPT_CLAIM_LEDGER_20260914.md` says the active object has exactly
eleven components and omits the fixed-matrix theorem. Those control records
need downstream reconciliation; they do not contradict the now-passing
current-source mathematics or LaTeX integration verified here.

## Mathematical comparison

Subject to the literal source repair above, the theorem and proof agree with
the two audited analytic records.

| Check | Assembled source | Evidence and independent audit | Result |
| --- | --- | --- | --- |
| Exact normalizer | (49) states `Z_A=epsilon^d K_(A,L)/(sqrt(2 pi)|det A|)` | Exact determinant factorization has the same factor | pass |
| Matrix cutoff | (50) gives the soft-side trace bound and hard-side `|det A| exp(-ds/2)` bound | Both bounds and their directions are independently derived | pass |
| Phase constants | (51)--(52) retain the isotropic beta and cutoff constants in `K_(A,L)` | The external `|det A|^(-1)` factor is the only change | pass |
| Fibre transformation | (53) has no residual determinant and uses `|A^(-1)w|^2` | Matches the audited inverse map and Jacobian | pass |
| Critical coordinate | (54) has the per-sign factor `log(1+T_L)/(2K_(A,L))` | Matches the audited logarithmic-coordinate Jacobian | pass |
| Subcritical target | Position factor is `(1/2-q)|z|^(-2q) 1_{|z|<1}` | Has unit mass for `q<1/2` and matches the audited target | pass |
| Scope | Fixed `d`, fixed `A in GL_d(R)`, explicit Gaussian family; singular maps, matrix fields, variable codimension, and general fibres excluded | Consistent with the evidence boundary | pass |

The wording ``the three conclusions ... remain true'' correctly imports the
three explicitly displayed normalizer and joint-TV conclusions of
Theorem `thm:fixed-codimension-polynomial-phase`; the following sentence
correctly specifies that the normal-coordinate limit remains `N_d(0,I_d)`.
No unsupported determinant factor, extension to singular matrices, or
priority statement was found in the manuscript section.

## Assembly and reproducibility check

`log_tail_main.tex` inputs the new source after the fixed-codimension
polynomial-phase extension. A fresh command from
`manuscript/r2_beta_phase`,

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
```

completed successfully twice on 2026-09-15 and produced a 21-page A4 PDF.
The compiler emits no undefined-reference or LaTeX error. `pdftotext` from
the final PDF has no occurrence of `qquad` or `qquadq`; this separately
checks the repair that TeX diagnostics alone cannot detect.

Audited current hashes at this replay:

```text
0614384ee525518863e5a79069e622e4691c0c2900fc7ed85f2e04a0be57d247  log_tail_fixed_matrix_polynomial_phase_extension.tex
deb93940eb781ffad5418a6ee2f21f9d93e56d084ab91a6d81f48e07aa265d66  log_tail_main.tex
35534fc192443a5b473495bfedd0b61a61ec906c7b8032d3cbc8070dc72da478  log_tail_main.pdf
```

## Required disposition

The fixed-matrix result passes the current-manuscript mathematical and LaTeX
integration audit. Reconcile the execution ledger, claim ledger,
current-source counts, and readiness matrix from this evidence before using
the new input in any release-control assessment. The analytic result remains
strictly scoped to the displayed finite-dimensional fixed-invertible-matrix
Gaussian family and remains `priority_unverified` pending the separate
direct-source gate.
