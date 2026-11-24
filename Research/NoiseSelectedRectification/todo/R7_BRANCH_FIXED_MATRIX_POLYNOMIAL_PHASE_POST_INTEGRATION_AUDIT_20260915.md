# R7 branch-fixed-matrix polynomial phase post-integration audit (2026-09-15)

Status: **pass for the displayed fixed two-branch Gaussian family.** This is
an independent post-integration check of
`manuscript/r2_beta_phase/log_tail_branch_fixed_matrix_polynomial_phase_extension.tex`
and its input from `log_tail_main.tex`. It does not establish priority,
novelty, journal fit, Q2 status, or submission readiness.

## Integrated source and scope

The main source inputs the extension at line 68, immediately after the
single-fixed-matrix extension. The theorem fixes `d >= 1`, `beta in R`, and
two matrices `A_+, A_- in GL_d(R)`, with the branch convention `s(x)=+` for
`x >= 0`. Its likelihood map is exactly

```text
F(x,y) = exp[-x^2/(2d)] (1+x^2)^beta A_(s(x)) y.
```

The closing scope sentence excludes singular matrices, matrix fields,
varying codimension, and general noncompact fibres. The main introduction
also retains its explicit statement that it proves no theorem for general
noncompact fibres and makes no firstness or submission claim. The local
phrases "sharp two-branch extension" and "new feature" describe the proved
extension and determinant-weighted sign law; they are not a literature or
priority assertion.

## Independent mathematical check

I independently compared the integrated theorem and proof with
`R7_BRANCH_FIXED_MATRIX_POLYNOMIAL_PHASE_EVIDENCE_20260915.md` and the
preceding independent audit.

Writing `C_s=A_s^T A_s`, `a_s=|det A_s|^(-1)`, and
`D_s(v)=det(I_d+exp(v)C_s^(-1))^(-1/2)`, Gaussian integration on each
half-line and `t=x^2` give

```text
Z(epsilon) = epsilon^d/[2 sqrt(2 pi)]
             [a_+ K_(+,L) + a_- K_(-,L)].
```

The displayed factor `1/2` is the one-sided `t=x^2` Jacobian, and the
factor `a_s` occurs once from determinant factoring. This reproduces the
normalizer identity in both the evidence and the manuscript. The branchwise
bounds on `D_s` are sufficient for the existing scalar cutoff proof, so the
three `K_(s,L)` asymptotics produce precisely the manuscript constants:

| Phase | checked normalizer limit |
| --- | --- |
| `q>1/2` | `Z/epsilon^d -> a B(1/2,q-1/2)/(2 sqrt(2 pi))` |
| `q=1/2` | `Z/[epsilon^d log(1+T_L)] -> a/(2 sqrt(2 pi))` |
| `q<1/2` | `Z/[epsilon^d T_L^(1/2-q)] -> a/[2(1/2-q)sqrt(2 pi)]` |

For `W=F(X,Y)/epsilon`, the manuscript's inverse-fibre Jacobian

```text
dy = epsilon^d exp(x^2/2)(1+x^2)^(-q) a_s dw
```

gives its exact density (58), with no duplicated determinant factor. After
the three stated coordinate changes, its pointwise limits are respectively
`(a_s/a) rho_q(r) phi_d(w)`, `(a_s/a) 1_(0,1)(u) phi_d(w)`, and
`(a_s/a) 2 kappa r^(-2q) 1_(0,1)(r) phi_d(w)`. Each has total mass one over
both signs; Scheffe's lemma therefore supports all three total-variation
claims. Thus the sign law is `p{s}=a_s/(a_++a_-)`, and the `A_-=I_d`,
`A_+=2I_d` counterexample correctly gives positive-sign mass
`2^(-d)/(1+2^(-d))`.

No constant, Jacobian, phase-boundary, or total-variation defect was found.

## Fresh manuscript replay and visual check

From `manuscript/r2_beta_phase`, I ran twice:

```text
pdflatex -interaction=nonstopmode -halt-on-error \
  -output-directory=/tmp/nsr_r7_branch_post_audit_20260915_b log_tail_main.tex
```

Both passes exited successfully. The selected log scan for undefined
references, citations, LaTeX warnings, errors, and overfull/underfull boxes
returned no diagnostic: its only matches were package metadata lines
containing the word `error`. `pdfinfo` reports a 22-page A4 PDF; `pdffonts`
reports all listed fonts embedded. I rendered page 18, where the new section
begins: the heading, theorem, displayed equations, and page break are
legible with no overlap or clipping.

Fresh replay hashes:

```text
776c40927c99d0c92958939ced47eb4c35c6fd0e3dfd3d1525c51ffdd9989a3c  log_tail_main.tex
6aff3d099e7b7b7d44bb9526284ba437762f5ff36ca348b4e4bb2241b02e6096  log_tail_branch_fixed_matrix_polynomial_phase_extension.tex
59707aa30f5b81799237c2d4284cd65d365dced818ddb10e9a5b6325c12ba294  /tmp/nsr_r7_branch_post_audit_20260915_b/log_tail_main.pdf
```

This pass certifies the displayed finite-dimensional, fixed-matrix proof and
its current manuscript integration only. Conventional Gaussian integration,
cutoff asymptotics, and Scheffe arguments remain mathematical proof text;
this record is not a Lean formalization or a general theorem certificate.
