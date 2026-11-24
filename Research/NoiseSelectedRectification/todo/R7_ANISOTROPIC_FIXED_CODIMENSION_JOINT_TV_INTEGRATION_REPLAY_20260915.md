# R7 anisotropic fixed-codimension joint-TV integration replay

Date: 2026-09-15

Status: **historical source-integration and reproducibility replay passed.**
The then-pending assembled-source audit subsequently passed in
`R7_ASSEMBLED_EIGHTEEN_PAGE_INDEPENDENT_AUDIT_20260915.md`. This changes no
priority, originality, Q2, or submission status.

## Integrated scope

`log_tail_anisotropic_fixed_codimension_extension.tex` now includes
Theorem `thm:anisotropic-fixed-codimension-joint`. For fixed `d`, Borel
matrices `A_+`, `A_-` in `GL_d(R)`, and uniform singular bounds

```text
a0 |v| <= |A_s(t)v| <= a1 |v|,
```

it gives the determinant-weighted clipped cumulative coordinate
`U_epsilon`, normal coordinate `W_epsilon=F(X,Y)/epsilon`, and the scoped
bound

```text
d_TV(Law(U_epsilon,W_epsilon), Unif(0,1) tensor N_d(0,I_d))
 <= [d^2 a0^(-(d+2)) + 2] a1^d / T_L^2.
```

The proof presents the exact matrix Gaussian change of variables, the inner
deficit `D`, the clipped-tail mass `J`, the relation `I=B-D+J`, and the
finite-measure TV comparison. It states the scalar `A_s=b_s I_d`
specialization and retains the fixed-finite-dimensional boundary.

## Reproducible build and rendering

From `manuscript/r2_beta_phase`, two consecutive commands

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
```

completed successfully. The second log contains no undefined-reference,
citation, overfull-box, underfull-box, warning, or fatal-error diagnostic.
`pdfinfo` reports an 18-page A4, unencrypted PDF; `pdffonts` reports embedded
fonts. Rendered PDF pages 13--15, which contain the integrated anisotropic
statement and proof, were visually checked for clipping, overlap, blank
output, and unreadable formulae.

Current hashes:

```text
4299bd0ee7e459de8e27bd2d0d399d4dfdeef0d5ddbb6aaa5572c8d21982f474  log_tail_main.tex
c9439629bd17a8ef7839bce9c9b4c0a9f23e9f1607519f415f5a7b9c659e1951  log_tail_codimension_two_escape_extension.tex
e5e94291ba3ee1b2de8a918725a791ec2c61fdc4671cee94534093a8eb695779  log_tail_anisotropic_fixed_codimension_extension.tex
047867175944d6e5fdae5d076d0e6cf74ede64b89d14504a42787137068cb243  log_tail_main.pdf
```

## Claim-language and audit boundary

The scalar/vector variable declaration was subsequently corrected to
`X in R`, `Y in R^d`; this presentation repair does not change the proof,
the displayed matrix bound, or the rendering result. The ten active inputs
were scanned for publication-priority terms. The only
matches for `first` or `exactly` in the added source are mathematical proof
words, and no affirmative firstness, novelty, Q2, or submission-ready claim
occurs. The prior independent audit
`R7_FIXED_CODIMENSION_ANISOTROPIC_NORMAL_EXTENSION_INDEPENDENT_AUDIT_20260915.md`
checks the mathematical matrix reduction and TV constant before source
integration. It was not an independent audit of the assembled 18-page source
at the time of this replay. That later audit is now recorded in
`R7_ASSEMBLED_EIGHTEEN_PAGE_INDEPENDENT_AUDIT_20260915.md`; R7 nevertheless
remains `priority_unverified` because source comparison, priority, provider
classification, and final release gates are distinct.
