# G1 Ievlev primary-text recovery and theorem audit (2026-09-14)

Status: **primary text recovered and checked; this is a comparator-scope
audit, not a novelty or NSR-S proof.**

## Recovered primary artifact

Pavel Ievlev, *Laplace Asymptotics near Stratified Minimum Sets*, arXiv
`2608.02626v1`, was recovered on 2026-09-14 through the versioned public
arXiv endpoints:

```sh
curl -L --connect-timeout 10 --max-time 35 \
  'https://arxiv.org/pdf/2608.02626v1.pdf'
curl -L --connect-timeout 10 --max-time 35 \
  'https://arxiv.org/html/2608.02626v1'
curl -L --connect-timeout 10 --max-time 35 \
  'https://arxiv.org/e-print/2608.02626v1'
```

The PDF is 59 letter pages, identifies the author as Pavel Ievlev, and has
SHA-256
`5f67a4cf946c9e4f2fcdf81e80d1829e483887d69127fbdef12ec82bd0789db7`.
The HTML conversion has SHA-256
`9299db1dff0ad0c76b8ba5fe5c6b791ecfd1c2970755010b0f32aac96ae37347`;
the gzip source archive has SHA-256
`41b2b860ff30658a41bd1d7af0263c57d0ca0c645cda08e507475c5a1f6484ec`.
The arXiv OAI record independently identifies v1, author, title, date, and
CC-BY-4.0 license. Its response has SHA-256
`c177f1eee0461d5838ce49dc5a67d5dcdae5813c50f4f854736f5059686275f9`.

## Checked statements

The relevant primary pages are PDF pp. 5--8 and 21--22; the HTML anchors are
Assumption 2.1, Assumption 2.3, and Theorem 3.23. Their exact operative
scope is as follows.

| Primary item | Checked hypotheses or conclusion | Consequence for this comparison |
| --- | --- | --- |
| Setup, PDF pp. 5--6 | `(N,g)` is a `C^2` Riemannian manifold; `f` is continuous and bounded below; `a` is measurable; `M={f=f_0}` is nonempty and **compact**. | A noncompact NSR-S fibre is outside the displayed setup. |
| Assumption 2.1, PDF p. 6 | There is `z_*` with `integral |a| exp(-z_* f)<infinity`; outside every sufficiently small tube around `M`, `f >= f_0+delta_epsilon`. | This is a supplied global integrability and exterior-separation condition. It is not derived from an NSR-S allocation or intrinsic `G_q` budget. |
| Assumption 2.3, PDF pp. 6--8 | `M` has finitely many `C^2` embedded strata, a finite Borel refinement, supplied `C^1` maps, measurable base-dependent normal cells, pairwise-a.e.-disjoint images covering the tube, and a supplied measurable change-of-variables Jacobian. | Finite adapted normal-cell disintegration is an explicit premise, not a consequence of arbitrary stratification. |
| Theorem 3.23, PDF pp. 21--22 | Under 2.1 and 2.3 **and assuming each finite piece already has an expansion** `(3.54)`, it sums the finite pieces and selects the smallest exponent; if `K_* != 0`, it gives `I(z) ~ exp(-z f_0) z^{-Q_*}K_*`. | It is a scalar finite-piece leading-term assembly theorem. It neither derives the local expansions nor states a normalized posterior-law conclusion. |

This corrects the previous historical transcription in one material respect:
Theorem 3.23 does not itself establish the cellwise expansions. It assumes
them before carrying out the finite global comparison.

## NSR-S implication screen

1. NSR-S does not imply the Ievlev hypotheses in general: the target allows a
   noncompact sheet and countably many allocated cells, whereas the checked
   source assumes compact `M` and a finite supplied disintegration.
2. The Ievlev hypotheses do not imply NSR-S: its supplied finite coordinate
   cells do not provide an `F`-derived allocation, cross-cell tail control, or
   intrinsic `G_q` budget.
3. Theorem 3.23 does not supply the NSR-S bounded-Lipschitz posterior law: it
   is an unnormalised scalar integral theorem with a finite sum, conditional
   on already-proved piece expansions.
4. The NSR-S target does not imply Ievlev's conclusion without separately
   supplying compactness, a finite normal-cell disintegration, and the
   per-piece expansions required by `(3.54)`.

The primary text therefore supports a precise source-level non-inclusion for
the general NSR-S target. It does not establish priority, and it does not
resolve the separate G1-2 literal `G_q`-translation obligation.
