# R7 Ellis--Rosen II primary comparator audit (2026-09-23)

**Status:** `primary_text_recovered`; `non-subsumed` **only at the displayed
Ellis--Rosen II theorem scope**.  This is a bounded hypothesis/conclusion
comparison for the active exact R7 family.  It neither settles Ellis--Rosen I
nor establishes priority, originality, firstness, journal fit, Q2 status, or
submission readiness.

## Target screened

The target is the fixed two-dimensional Gaussian tilt displayed in
`manuscript/r2_beta_phase/log_tail_main.tex` and
`log_tail_section.tex`: its likelihood-zero fibre is
\(\mathbb R\times\{0\}\), the transverse coefficient tends to zero along
that fibre at infinity, and the stated escape results use family-dependent
coordinates and total variation.  The target is not asserted to be a general
noncompact-fibre theorem.

A displayed comparator statement would directly include this target only if
its hypotheses admitted the noncompact zero/minimum geometry and loss of
transverse coercivity at infinity, and its conclusion yielded the claimed
normalizer/escape-coordinate law.  A compact-manifold weak-limit theorem does
not meet that test.

## Primary source and reproducible recovery

The source recovered on **2026-09-23 23:33--23:34 HKT** is:

> Richard S. Ellis and Jay S. Rosen, *Asymptotic Analysis of Gaussian
> Integrals, II: Manifold of Minimum Points*, *Communications in Mathematical
> Physics* **82** (1981), 153--181,
> DOI [10.1007/BF02099914](https://doi.org/10.1007/BF02099914).

The readable publisher PDF was obtained from the lawful public endpoint:

```sh
curl -L --max-time 60 -A 'Mozilla/5.0' -sS \
  'https://link.springer.com/content/pdf/10.1007/BF02099914.pdf' \
  -o /tmp/ellis_rosen_ii_20260923.pdf
file /tmp/ellis_rosen_ii_20260923.pdf
pdfinfo /tmp/ellis_rosen_ii_20260923.pdf
sha256sum /tmp/ellis_rosen_ii_20260923.pdf
pdftotext -layout /tmp/ellis_rosen_ii_20260923.pdf \
  /tmp/ellis_rosen_ii_20260923.txt
```

| Check | Result |
| --- | --- |
| Transport result | HTTP 303 from Springer content endpoint followed by a PDF response |
| File identity | PDF 1.3, 29 pages; title in PDF: *Asymptotic Analysis of Gaussian Integrals, II: Manifold of Minimum Points* |
| SHA-256 | `8f12662bf8c298521b3666ac3461e60853232159a393a2913123141d71033b2d` |
| Printed pages read | 153--160, 161--166, and theorem-proof conclusion at 172--173 |
| DOI metadata cross-check | Crossref resolves `10.1007/BF02099914` to the same title and 1981 publication record |

The independent recovery of Ellis--Rosen I remains a separate task.  The
publisher PDF route for I was also tested on 2026-09-23 at
`https://www.ams.org/tran/1982-273-02/S0002-9947-1982-0667156-0/S0002-9947-1982-0667156-0.pdf`;
it returned HTTP 403 Cloudflare challenge HTML (5,618 bytes; SHA-256
`fb5e9b22dc2c005b951e2d709220d435b5ee77280f4b7e9270fc37aaa26e7978`),
not a PDF.  This failure says nothing about its theorem content.

## Read theorem text and comparison

| Primary locator | What the recovered text actually states | Comparison with R7 |
| --- | --- | --- |
| p. 153, (1.1)--(1.2) | The source studies \(J_n=\int \phi(Y/\sqrt n)e^{-nF(Y/\sqrt n)}dP_A(Y)\), with bounded smooth \(\phi\), a strictly positive trace-class covariance, and the displayed lower bound on \(F\). | This is a scaled Gaussian-function-space integral.  It is not by itself an escape-coordinate TV theorem for the R7 fixed-prior tilt. |
| pp. 154--155, text preceding Theorem 1 and (1.6) | It assumes the minimum set \(M\) is a smooth **nondegenerate** submanifold, with \(G''(x)>0\) on the normal space \(N_x\) for every \(x\in M\).  The text expressly notes that \(M\) is compact. | The R7 zero fibre is noncompact and its transverse coefficient decays to zero at infinity.  These are not the compact, globally nondegenerate minimum-manifold hypotheses read here. |
| p. 155, Theorem 1 | Under that smooth nondegenerate-manifold hypothesis, it supplies an asymptotic expansion of \(e^{nG^*}J_n\) involving integration over \(M\). | This is an unnormalised expansion under the preceding hypotheses; it does not state an R7 escape-coordinate TV law. |
| p. 157, Theorem 3; pp. 172--173, proof | The normalized \(Q_n\) converges against every bounded continuous functional to a measure \(c(x)dV_M(x)/\int_Mc(x)dV_M(x)\) concentrated on \(M\). | The stated mode is bounded-continuous/weak convergence on a compact minimum manifold, not total variation after a coordinate that escapes to infinity. |
| p. 159, Lemma 1(a); pp. 161--162, proof setup | Lemma 1(a) states that minimum points of \(G\) form a nonempty **compact** set; the proof then uses compactness to obtain a uniformly tubular neighbourhood and to localize all leading mass. | This exact compactness/localization mechanism excludes the R7 mechanism of leading mass escaping along the noncompact zero fibre. |

## Bounded conclusion

The recovered Ellis--Rosen II primary text is a direct compact
minimum-manifold comparator.  At its displayed Theorem 1/3 scope, it does not
directly instantiate the R7 family: its compact minimum set and global
nondegeneracy framework do not supply the R7 noncompact fibre with coercivity
loss at infinity, and its normalized conclusion is weak convergence rather
than the R7 escape-coordinate total-variation conclusion.

This is not a claim that Ellis--Rosen I, another Ellis--Rosen result, or any
other literature cannot cover R7.  Ellis--Rosen I remains `source_limited` at
theorem level after the one recorded accessible endpoint returned challenge
HTML.  Consequently the R7 route remains `priority_unverified`.
