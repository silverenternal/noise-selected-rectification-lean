# Independent post-integration audit: R7 codimension-two escape (2026-09-15)

Status: **passed for manuscript integration and reproducibility after two
scope-description repairs.** This checks only the stated exact
three-dimensional Borel-coefficient Gaussian family. It establishes no
priority/originality, general noncompact-fibre theorem, Q2 classification, or
submission readiness.

## Statement-to-proof check

The integrated file
`manuscript/r2_beta_phase/log_tail_codimension_two_escape_extension.tex`
contains exactly two mathematical conclusions for the added family.

| integrated result | audit result | evidence in the displayed proof |
| --- | --- | --- |
| power-kernel replacement | pass | The mean-value bound applies to nonnegative measurable `h`; the two finite error hypotheses control the inner difference and outer tail. |
| sign normalizer and sign-ratio iff | pass | Conditioning over the two normal coordinates gives the exact reciprocal kernel with prefactor `epsilon^2/sqrt(2 pi)`; `t=|x|` contributes one half-line per sign. The `T=2 sqrt(L)` bounds are `2/T` and `1/T`, and the reciprocal-square cumulative denominator is order `T`. |
| cumulative-coordinate joint-TV law | pass | The `w=exp(-t^2/4)b_s(t)y/epsilon` Jacobian gives the exact joint density. The inner deficit is at most `4/(c0^4 T)`, clipped-tail mass is at most `2/T`, `I=B-D+J`, and the normalized finite-measure comparison gives the stated `(4/c0^4+2)c1^2/T^2` bound. |
| Borel coordinate map | pass | Bounded positive Borel coefficients make each `A_s` absolutely continuous and strictly increasing, so the branchwise cumulative change is valid. Its clipped tails are correctly retained as endpoint atoms of total mass `J/I`. |
| linear-coordinate boundary | pass | The alternating dyadic calculation yields the two ideal interval limits `1/4` and `2/3`; the proved TV bound transfers their discrepancy to the actual law. |

The integrated conclusion is therefore a joint total-variation result only
for `(U_epsilon,F_b/epsilon)` in the exact Borel family. It does not imply a
linear `|X|/T_L` law for arbitrary Borel coefficients, a result for arbitrary
codimension-two fibres, or a general posterior theorem.

## Scope and source-comparison repairs

Two current-state descriptions were stale after the joint theorem was added.
They were repaired in this audit:

* `log_tail_main.tex` now calls the added result a sign-marginal **and
  cumulative-coordinate joint total-variation** calculation, rather than
  sign-marginal only.
* `R7_CODIMENSION_TWO_GAUSSIAN_ESCAPE_PRIMARY_SOURCE_RECOVERY_20260915.md`
now records the exact-family joint law and continues to limit its
Bolthausen/Hwang comparison to a bounded non-inclusion.

The manuscript's comparison paragraph correctly says Hwang and
Hult--Lindskog do not directly instantiate this noise-indexed model. The
separate primary-source record additionally bounds Bolthausen. None of these
finite comparisons is exhaustive or supports priority, originality, Q2, or a
submission claim.

## Isolated replay

An isolated input copy was built in `/tmp/r7-codim2-post-audit.9calqL`:

```sh
cp manuscript/r2_beta_phase/*.tex /tmp/r7-codim2-post-audit.9calqL/
cd /tmp/r7-codim2-post-audit.9calqL
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
rg -n -i 'undefined|LaTeX Warning|Citation.*undefined|Reference.*undefined|Overfull|Underfull|Error' log_tail_main.log
pdfinfo log_tail_main.pdf
pdffonts log_tail_main.pdf
```

The second `pdflatex` pass completed successfully. The selected log scan had
no diagnostic match; the only `Error` substring was the package name
`infwarerr`. `pdfinfo` reports 16 A4 pages, PDF 1.7, and no encryption.
`pdffonts` reports every listed font embedded. Replay hashes were:

```text
e7e5756bdc84199b0778bac0d1f3da31d1050aa2db337bd5bbf7618eab603996  log_tail_main.tex
5ea53b4d857d3ed237e11f5f9b1cb6510ab33451c76e7bd1116750906df6c8e3  log_tail_codimension_two_escape_extension.tex
140c8e5e45786010b71b298d298acf751ff545c99e6f6b21fd5d787a10531fef  log_tail_main.pdf
```

This replay proves only the current copied-input source compiles and renders
with the stated diagnostics. R7 remains `priority_unverified`.
