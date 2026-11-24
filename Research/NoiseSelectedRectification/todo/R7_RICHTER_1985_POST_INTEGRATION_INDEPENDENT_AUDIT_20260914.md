# R7 Richter 1985 post-integration independent audit (2026-09-14)

Status: **passed for the exact bounded comparison in the current draft and
for an isolated manuscript replay.** This audit does not establish priority,
originality, an exhaustive literature screen, Q2 fit, submission readiness,
or acceptance. R7 remains **`priority_unverified`**.

## Object audited

The audited source is the current canonical
`manuscript/r2_beta_phase/log_tail_main.tex`, in particular its Richter
paragraph (lines 142--149) and bibliography entry (lines 229--234). The
underlying comparator record is
`R7_RICHTER_1985_ESCAPE_TO_INFINITY_GAUSSIAN_PRIMARY_COMPARATOR_20260914.md`.
The audit tests whether the draft's limited source-scope description follows
from the recovered primary text; it does not ask whether Richter is the
closest or only relevant prior work.

## Independent primary-text replay

The publisher PDF was retrieved anew from

```text
http://www.ems-ph.org/journals/show_pdf.php?issn=0232-2064&vol=4&iss=3&rank=8
```

as `/tmp/r7_richter_independent_audit_20260914/richter.pdf`. Its SHA-256 was

```text
8d455ba7787d5cd0e1f176ba89850d1e2f9a941df1a3f2a92c3b459b98852595
```

which agrees with the existing recovery record. `pdfinfo` reports 11
unencrypted pages. A fresh `pdftotext -layout` extraction gives the English
abstract's statement that the article derives asymptotics for Borel sets whose
distance from the origin tends to infinity, and says it also deduces two
multivariate moderate-deviation limit theorems for iid vector sums.

The directly inspected theorem-page scope is as follows.

| Primary locator | Independent reading | Consequence for the draft wording |
| --- | --- | --- |
| pp. 257--259, definition (1), Lemma 1, Theorem 1 | The article defines a Gaussian integral for a Borel set and represents it using a radial/spherical fraction. | This is a scalar integral/probability result for a set; it does not introduce a small-noise likelihood or its fixed zero fibre. |
| pp. 260--262, Corollaries 1--3 | The source treats a system of Borel sets indexed by the scale and gives scalar Gaussian-integral asymptotics under radial-fraction hypotheses. | The manuscript accurately calls the relevant objects prescribed moving Borel sets and scalar probabilities. |
| pp. 262--264, Section 3 and Lemmas 2--6 | The section expressly studies Borel sets whose distance from the origin tends to infinity and derives tail/shell/geometry estimates. | No inspected statement has a transverse coefficient depending along a fixed noncompact minimizer line, an R7 tail-exponent phase transition, or a normalized escape-coordinate law. |
| pp. 265--266, Theorems 2--3 | The final results are probability approximations for moderate deviations of iid-vector sums. | They are not a total-variation limit theorem for a normalized small-noise posterior/marginal. |

Accordingly, the manuscript statement that the *checked statements* omit a
fixed noncompact likelihood zero fibre, a degenerating transverse coefficient,
a tail-exponent phase transition, and an escape-coordinate total-variation
conclusion is accurate at this theorem-page scope. It correctly does not say
that Richter excludes all related results, nor that the R7 family is first.

## Isolated manuscript replay

An isolated output directory was used so the canonical PDF and auxiliary
files were not used as verification inputs:

```sh
cd manuscript/r2_beta_phase
mkdir -p /tmp/r7_richter_manuscript_audit_20260914_b
pdflatex -output-directory=/tmp/r7_richter_manuscript_audit_20260914_b \
  -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -output-directory=/tmp/r7_richter_manuscript_audit_20260914_b \
  -interaction=nonstopmode -halt-on-error log_tail_main.tex
rg -n -i 'LaTeX Warning:|undefined references|Citation .+ undefined|Overfull \\hbox|Underfull \\hbox|^!' \
  /tmp/r7_richter_manuscript_audit_20260914_b/log_tail_main.log
pdfinfo /tmp/r7_richter_manuscript_audit_20260914_b/log_tail_main.pdf
pdffonts /tmp/r7_richter_manuscript_audit_20260914_b/log_tail_main.pdf
```

Both `pdflatex` passes completed successfully. The precise diagnostic search
returned no matches. The PDF is an 11-page A4 document; `pdffonts` reports
every listed font embedded and subsetted. Text extraction from page 10 shows
the complete Richter paragraph in the primary-source comparison section,
with its explicit priority qualification. The audited source hash is

```text
7d23bf377a089c5e5018185ba51ac31d9e282478d3b8df81aa2d6e6f1dd65b43
```

and the isolated replay PDF hash is

```text
8bcaa87345ca37980ca0b07198d3e5d8be87b9c4c99b0774ce596746adddff66
```

The PDF hash is only a replay identifier because pdfTeX metadata can vary.

## Scope decision

The source and the draft agree on the limited claim: Richter supplies
adjacent primary evidence about Gaussian probabilities of moving distant
sets, but the checked theorems do not directly instantiate the exact R7
fixed-fibre, tail-degenerate, normalized total-variation family. This narrows
one comparator class only. The direct joint-hypothesis/joint-conclusion
literature screen remains incomplete, so the correct status remains
`priority_unverified`. No manuscript, Lean, trusted-boundary, or execution
ledger file was changed by this audit.
