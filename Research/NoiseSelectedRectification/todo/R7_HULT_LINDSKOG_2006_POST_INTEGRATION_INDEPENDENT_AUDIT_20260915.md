# Independent post-integration audit: Hult--Lindskog comparison (2026-09-15)

Status: **passed as a bounded manuscript-comparison and reproducibility
audit.** It establishes no priority, firstness, novelty, exhaustive source
screen, Q2 status, or submission readiness. R7 remains `priority_unverified`.

## Object audited

The audited current source is
`manuscript/r2_beta_phase/log_tail_main.tex`, lines 100--108: the sole
Hult--Lindskog comparison paragraph, its one `\\cite{HultLindskog2006}`, and
the one bibliography entry at lines 238--242. The source record is
`R7_TWO_SIDED_SIGN_RATIO_PRIMARY_COMPARISON_20260915.md`; its independent
primary-source audit is
`R7_HULT_LINDSKOG_2006_TAIL_MEASURE_COMPARATOR_INDEPENDENT_AUDIT_20260915.md`.

## Fresh theorem-page reconciliation

The retained publisher PDF `/tmp/r7_hult_lindskog_2006.pdf` was independently
read at PDF pages 6--8 (printed pp. 126--128). Its SHA-256 is
`43d7324b2b4307b59eefa58cbd4c0134da506250d42ed9e21a2a260fceeca16a`.
Definition 3.2 defines regular variation of a single measure through the
scaled sequence `nu(n dot)`. Printed p. 127 lists formulations (i)--(v), and
Theorem 3.1(b) says precisely that those formulations are equivalent. In
particular, formulation (iii) is

```text
nu(t E)^(-1) nu(t dot) -> mu(dot) in M0 as t -> infinity,
```

for one fixed measure `nu` and one tail set `E` away from the origin.
Theorem 3.1(a) also concludes homogeneity of the limiting measure. The
boundary-null Euclidean sector statement is not part of Theorem 3.1: printed
p. 128 identifies `V_{u,S}` as a convergence-determining class when its
limiting boundary is null, and Theorem 4.1 gives a sufficient sector test.

| Current manuscript statement | Independent source finding | Result |
| --- | --- | --- |
| Theorem 3.1 is an equivalence for regular variation of one fixed measure. | It equates (i)--(v) after Definition 3.2 for one `nu in M0`. | Accurate. |
| It normalizes a scaled tail measure by a fixed tail-event mass. | This is exactly formulation (iii); it is one equivalence condition, rather than an extra conclusion valid without regular variation. | Accurate with the paragraph's stated regular-variation scope. |
| Boundary-null sectors determine limiting sector weights. | This is the Euclidean `M0` convergence consequence/discussion on p. 128 and Theorem 4.1, conditional on the displayed convergence and null boundary. | Accurate as a bounded follow-on statement, not an attribution of that fact solely to Theorem 3.1. |
| It does not state R7's posterior, arbitrary Borel branches, or sign iff. | None occurs in the checked definitions, theorem, or Euclidean-sector page. | Accurate finite non-inclusion comparison. |

The bibliography now matches the source's first-page identity: H. Hult and F.
Lindskog, *Regular variation for measures on metric spaces*, *Publications de
l'Institut Mathematique* `80(94)` (2006), 121--140, DOI
`10.2298/PIM0694121H`. The manuscript contains exactly one citation key and
one matching bibliography entry.

## Isolated reproduction

After the bibliography correction, all `manuscript/r2_beta_phase/*.tex`
inputs were copied to the independent directory
`/tmp/r7-hult-integration-current.1X9Tuu`; no source-directory auxiliary or
PDF was used. The replay was:

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
rg -n '^(LaTeX Warning:|! |Overfull \\|Underfull \\|.*undefined reference|.*undefined citations?)' \
  log_tail_main.log
pdfinfo log_tail_main.pdf
pdffonts log_tail_main.pdf
```

Both TeX passes completed. The final diagnostic scan returned no matches.
`pdfinfo` reports a 12-page A4 PDF titled *Escape Classifications for a
Noncompact Gaussian Small-Noise Family*. `pdffonts` lists only embedded,
subsetted Type 1 fonts. The current-source copy was then replayed after the
bibliography correction in `/tmp/r7-hult-integration-current.1X9Tuu`; its
main-source SHA-256 is
`3e105997554587a4b4ef301121c3723ef70ea13ae3edcc513a9edae7d6901b38`
and its PDF SHA-256 is
`1b520974ce93de7f6490cb49cedb0469b8876c6e755a86c91a465198a271c262`.
The PDF hash is a replay identifier only because build metadata can change.

## Disposition

The comparison paragraph correctly presents a bounded regular-variation
context and preserves the distinction between the fixed-measure theorem and
R7's exact noise-indexed family. It narrows no priority or release gate.
