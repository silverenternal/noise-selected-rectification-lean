# G1 Minea-Păltănea primary-source recovery (2026-09-13)

The actual publisher PDF has been recovered from the Internet Archive. This
resolves the missing-primary-bytes obstacle for this comparator. It does not,
by itself, pass the G1 gate or establish any non-implication/novelty result.

## Reproducible provenance

- Original archived publisher URL: `http://ssmr.ro/bulletin/pdf/58-1/articol_7.pdf`.
- Retrieval URL: <https://web.archive.org/web/20160908174523id_/http://ssmr.ro/bulletin/pdf/58-1/articol_7.pdf>.
- Archive timestamp: `20160908174523`.
- Discovery query: <https://web.archive.org/cdx/search/cdx?url=ssmr.ro/bulletin/pdf/58-1/*&output=json&filter=statuscode:200&collapse=urlkey>.
- CDX record gives status `200`, MIME `application/pdf`, archive digest
  `NTPJ6RC2CD2XC2FMHGRGRUTF7ZZFO6G2`. The CDX length is an archive-record
  field, not the downloaded uncompressed PDF length. The downloaded PDF
  SHA-1, encoded in base32, was independently recomputed and exactly matches
  `NTPJ6RC2CD2XC2FMHGRGRUTF7ZZFO6G2`.
- [PDF](../output/pdf/minea_paltanea_2015.pdf): 523795 bytes; SHA-256
  `2bce802a24c2a5846c574aa0d09080495867fe99b60f24091428b45660dcf785`.
- [Extracted text](../output/pdf/minea_paltanea_2015.txt): SHA-256
  `51c68e5eaee4e56530097276b0c046715540591ad5d0531dff946dfe1665c049`.
- [Saved CDX response](../output/pdf/minea_paltanea_2015_archive_cdx.json): SHA-256
  `98d88f9c71fb76833761ac254fe90d51e720bc8c1db151e680938d49cbf99194`.

Retrieval command (exit 0):

```sh
curl -L --fail --connect-timeout 10 --max-time 40 \
  'https://web.archive.org/web/20160908174523id_/http://ssmr.ro/bulletin/pdf/58-1/articol_7.pdf' \
  -o output/pdf/minea_paltanea_2015.pdf
pdftotext -layout output/pdf/minea_paltanea_2015.pdf output/pdf/minea_paltanea_2015.txt
pdfinfo output/pdf/minea_paltanea_2015.pdf
sha256sum output/pdf/minea_paltanea_2015*
```

`pdfinfo` reports 14 pages, no encryption, PDF 1.5, producer MiKTeX pdfTeX-1.40.11.
First-page text identifies Bucurel Minea and Eugen Păltănea, the exact article
title, *Bull. Math. Soc. Sci. Math. Roumanie*, Tome 58(106), No. 1, 2015, 81-94.
Pages 2, 3, 6, 7, and 8 were rendered with `pdftoppm` and visually inspected;
these display printed pages 82, 83, 86, 87, and 88, respectively. The formulas
below were checked against those rendered pages, not only extraction.

## Primary hypotheses and theorem statements

Write `I_λ(f) = ∫_a^b exp(λ R(t)) f(t) dt`, `I_λ = I_λ(1)`, and
`a_k = sqrt(-2π / R''(t_k))`.

**C0 (printed p. 82).**

1. `R : [a,b] → (-∞,0]`, with maximum 0.
2. `T_R \ {b} = {t_k | k ≥ 1} ⊂ (a,b)`, with `t_k` strictly increasing
   and tending to `b`.
3. `R` is continuous on `[a,b)`. There are strictly increasing sequences
   `u_k`, `v_k` with `t_k ∈ (u_k,v_k)` and `v_k ≤ u_(k+1)`, such that
   `R ∈ C²[u_k,v_k]`, `R''(t_k) < 0`, `R' > 0` on `[u_k,t_k)` and
   `R' < 0` on `(t_k,v_k]`.

Do not replace these hypotheses by global `C²[a,b]`: that is the classical
introductory setting, not the countable-maxima C0 setting of Theorem 1.

**Theorem 1 (printed p. 83).** Under C0, if `sqrt(λ) I_λ` has a finite
limit as `λ → ∞`, then `Σ a_k` converges; all endpoint-window normalized
integrals have finite limits; and a finite `B ≥ 0` satisfies

```text
B = lim_(δ→0+) lim_(λ→∞) sqrt(λ) ∫_(b-δ)^b exp(λR(t)) dt,
lim_(λ→∞) sqrt(λ) I_λ(f) = Σ_k a_k f(t_k) + B f(b),  for every f ∈ C[a,b].
```

Conversely, convergence of `Σ a_k` together with

```text
inf_(0<δ≤b-a) limsup_(λ→∞) sqrt(λ) ∫_(b-δ)^b exp(λR(t)) dt
 = inf_(0<δ≤b-a) liminf_(λ→∞) sqrt(λ) ∫_(b-δ)^b exp(λR(t)) dt < ∞
```

implies a finite limit of `sqrt(λ) I_λ`.

Thus summability of local Gaussian coefficients alone is not the theorem's
sufficient hypothesis, and the endpoint residual is not automatically zero.

**C1 and chart density (printed p. 86).** There is `m > 0` with
`R(u_k) = R(v_k) = -m²` for all k and `sup R = -m²` off the union of the
closed branch intervals. The paper notes that C1 forces discontinuity at `b`.
The inverse branches `τ_k : [-m,m] → [u_k,v_k]` solve `R(τ_k(s)) = -s²`,
and `τ'_k(0) = a_k / sqrt(π)`. Define `g(s) = Σ_k τ'_k(s)`.

**Theorem 2 (printed p. 87).** Under C0, C1, and `Σ a_k < ∞`, a real B
satisfies the full weighted asymptotic formula if and only if

```text
lim_(λ→∞) sqrt(λ) ∫_(-m)^m exp(-λs²) (g(s)-g(0)) ds = B.
```

**Theorem 3 (printed p. 88; proof p. 89).** Under C0, C1, and `Σ a_k < ∞`,
continuity of g at 0 implies the same formula with `B=0`. In particular, it is
sufficient that positive `A_k` have finite sum and

```text
2 sqrt(-R(t)) / |R'(t)| ≤ A_k,  t ∈ [u_k,v_k] \ {t_k},  for every k.
```

The proof identifies this with `0 < τ'_k(s) ≤ A_k`, then uses the Weierstrass
M-test to obtain continuity of the aggregate density. This is a concrete
existing chart-prescribed summable-majorant mechanism, and must be included
when comparing the project's physical-majorant proposal. It is materially
stronger evidence than an abstract-only or Theorem-1-only screen.

## Boundary and next audit action

This source treats scalar compact-interval Laplace integrals with ordered
isolated maxima accumulating at one endpoint. Theorem 3 already provides a
countable inverse-chart majorant sufficient condition. Neither observing a
different dimension nor renaming a majorant proves a strict non-implication.
The exact translation to the project's geometric `G_q` hypotheses remains a
separate comparison obligation; no such implication is asserted here.

Recommended parent updates: replace the current source-fetch blocker in the
Minea comparator row with this primary-source reference, audit Theorems 1-3
(rather than only Theorem 1), and retain any still-unproved intrinsic-condition
separation obligations. Historical timeout records should remain as history,
with a clear superseding recovery note. No gate or ledger status was changed
by this bounded source-recovery task.
