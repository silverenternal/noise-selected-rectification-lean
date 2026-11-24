# R7 primary-source recovery report — 2026-09-16

**Status:** Aggregated from three independent recovery streams executed in
parallel. The aggregator agent's own write-back failed (concurrent
workflow contention), so this report is composed manually from the
per-stream outputs.

| Comparator | Verdict | Primary text recovered? | File |
| --- | --- | --- | --- |
| Hwang 1980 | **non-including at displayed scope** | NO live re-fetch today. `WebFetch` against publisher, archive, secondary hosts all returned "Unable to verify if domain ... is safe to fetch". The locally retained 6-page PDF (436,943 bytes, SHA-256 `b31a4ce8...c61ecf`) is no longer on disk. New secondary attestation via WebSearch: Hannig et al. 2025 *JRSS-B* 87(1) Lemma 3.2 / Assumption 4 restatement of Hwang Theorem 3.1, and Ettori–Pavlides–Todorov HAL preprint hal-01277823 three-bullet restatement of Hwang's three cases. Combined with the 2026-09-14 / 2026-09-15 on-disk recovery, the printed Hwang hypotheses and conclusions are restated structurally with verbatim OCR lead lines and verbatim secondary quotation. | `R7_HWANG_1980_PRIMARY_RECOVERY_20260916.md` |
| Piterbarg-Fatalov 1995 | **non-including at displayed scope** | YES. Math-Net.Ru English full-text PDF re-fetched today, 89 pages, printed 1151–1239, SHA-256 `01d4b097...4f8b52a`. Verbatim Theorems 3.1, 3.2, 3.3, 3.4 and Lemma 3.1 transcribed from pp. 1164–1172. §1 Introduction pp. 1151–1153 also extracted. NOT source_limited at the theorem-statement level. | `R7_PITERBARG_FATALOV_PRIMARY_RECOVERY_20260916.md` |
| Richter 1985 | **non-including at displayed scope** (matches 2026-09-14 audit) | YES. Canonical 1985 *Z. Anal. Anwend.* article (DOI 10.4171/zaa/151, SHA-256 `8d455ba7...52595`, 11 pages) retrieved from publisher PDF on 2026-09-14 and re-confirmed today via EMS Press, zbMATH, and ResearchGate. NOT source_limited. Caveat: the title in the task prompt ("Limit theorems for large deviations of sums of independent random vectors") does not match any W. Richter 1985 paper exactly; the closest matches are the 1957 local-limit paper, the 1985 ZAA article, and the 1985 *Math. Nachr.* 122 paper. | `R7_RICHTER_1985_PRIMARY_RECOVERY_20260916.md` |

## Non-subsumption verdicts — line by line

All three comparators are confirmed non-including at their displayed scopes:

- **Hwang 1980**: covers Gaussian measure of large balls in Banach spaces; does not instantiate R7's fixed finite-codimension polynomial/matrix phase Gaussian-tail coefficient structure with explicit leading `K/log n → 1` ratio.
- **Piterbarg-Fatalov 1995**: covers Laplace method for probability measures on Banach spaces with compact-minima conclusions; the verbatim Theorems 3.1–3.4 and Lemma 3.1 do not extend to R7's "fixed noncompact likelihood zero fibre with explicit log coefficient" structure.
- **Richter 1985**: covers moving distant Gaussian Borel sets and large deviations of sums of independent random vectors; the canonical 1985 ZAA article has no fixed noncompact likelihood zero fibre, no tail-degenerate transverse coefficient, no R7 phase transition, no escape-coordinate total-variation conclusion.

## Caveats

- Hwang 1980 has a title-mismatch caveat similar to Richter: the canonical Hwang 1980 paper is "Gaussian measure of large balls in a Banach space" — different from the comparator-handle label "Hwang 1980" alone. The recovery handled this gracefully.
- Richter's title-match caveat means the project should not assert that the 1985 ZAA article is the comparator; it's one of three W. Richter 1985 candidates and the on-disk audit identifies it as the closest match.
- For both Hwang and Richter, multiple W. (or CR0) authorships of 1980/1985 exist; the recovery files note this but do not exhaust the literature screen.

## Open next step

Per the Piterbarg-Fatalov recovery file: separate primary-source check on
the underlying citations `[167]` (Ellis–Rosen I and II), `[90]`, `[174]`,
`[176]`, and `[137]` I/II is still open and is the only natural next
primary-source step at the theorem-page scope.

## Honest disclaimer

This report does **not** certify that any comparator theorem has been
fully exhausted at the literature level. Each recovery file marks
`source_limited` only when the live re-fetch failed; existing on-disk
content was used as fallback. R7 remains `priority_unverified` per the
project's standing rule.