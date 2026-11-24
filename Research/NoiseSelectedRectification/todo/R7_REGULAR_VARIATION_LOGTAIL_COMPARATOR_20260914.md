# R7 regular-variation and logarithmic-tail comparator audit

Status: **two primary transform theorems recovered and read; R7 priority
remains unverified.**  This is a theorem-scope audit, not an assertion that
the displayed R7 result is new or that the search is exhaustive.

## R7 statement tested

The target is the fixed Gaussian family recorded in
`R7_CRITICAL_ASYMMETRIC_TAILS_20260914.md`.  At the critical exponent its
evidence has the form

```text
Z^c(epsilon) ~ epsilon A_L (c_+^(-1)+c_-^(-1))/(2 sqrt(2 pi)),
A_L ~ log log(1/epsilon),
```

and, after the noncompact coordinate
`R_L=log(1+X^2)/A_L` and the exact normal coordinate
`W_epsilon=F_c(X,Y)/epsilon`, the tilted laws converge in total variation to
a sign mixture times `Unif(0,1)` times `N(0,1)`.  The coefficient `c` is only
Borel, globally bounded above and below, and has fixed positive two-sided tail
limits.  The comparison question is whether a recovered regular-variation or
Laplace-transform theorem already supplies this evidence plus this escaping
normalized law.

## Recovered primary sources

| source | retrievable text and check | displayed result read | relevance boundary |
| --- | --- | --- | --- |
| David Drasin, *Tauberian Theorems and Slowly Varying Functions*, **Transactions of the American Mathematical Society** 133 (1968), 333--356, DOI [10.1090/S0002-9947-1968-0226017-4](https://doi.org/10.1090/S0002-9947-1968-0226017-4), [AMS PDF](https://www.ams.org/journals/tran/1968-133-02/S0002-9947-1968-0226017-4/S0002-9947-1968-0226017-4.pdf) | Local retained primary PDF: `/tmp/r7_drasin_1968_tauberian_slow.pdf`; 24 PDF pages, SHA-256 `ed122aa1575dbf49d95b71c1f1c27dbec291dd599bce8a753948ea01f44db7e4`.  `pdftotext -layout` retained at `/tmp/r7_drasin_1968_tauberian_slow.txt`.  Printed pp. 333--335, 348--349, and 353--354 were read. | Theorem 1, printed p. 335, turns a positive-kernel convolution ratio into `f(x)=exp(lambda x) psi(x)` with `psi(x+a)/psi(x)->1` for each fixed `a`; Theorem 4, p. 348, gives the converse.  Lemma 10, p. 349, gives uniformity of the slow-variation ratio on bounded shifts.  Theorem 6, p. 353, gives the corresponding one-sided convolution statement. | This is direct primary evidence that translation-slow variation and positive-kernel Tauberian passage are classical.  Its objects are scalar functions and one-dimensional convolutions in log coordinates.  It does not state R7's Gaussian two-variable likelihood, a normal scale degenerating along a noncompact zero fibre, an `epsilon log log(1/epsilon)` evidence formula, or a normalized/TV limit. |
| J. L. Geluk, *Abelian and Tauberian Theorems for O-Regularly Varying Functions*, **Proceedings of the American Mathematical Society** 93 (1985), 235--241, DOI [10.1090/S0002-9939-1985-0770528-5](https://doi.org/10.1090/S0002-9939-1985-0770528-5), [AMS PDF](https://www.ams.org/journals/proc/1985-093-02/S0002-9939-1985-0770528-5/S0002-9939-1985-0770528-5.pdf) | Local retained primary PDF: `/tmp/r7_0_regular_1985.pdf`; 7 PDF pages, SHA-256 `ef12c7222b5eb1036cf42fc396e6a7c8d5c11e44158515c65094d3272ec808e8`.  Text extraction: `/tmp/r7_0_regular_1985.txt`.  Printed pp. 235--241 were read. | The paper defines `O`-regular variation at p. 235 and studies `f(a)=integral_0^infinity p'(a s) f(s) ds` at (7).  Theorem 1, p. 236, is its Abelian bound for such transforms.  Theorems 2--5, pp. 237--240, are Tauberian converses and a Laplace--Stieltjes application. | This gives primary transform-level precedent even beyond exact slow variation.  Its conclusions are comparability/index statements (`f(t)` comparable to `f(1/t)` and bounded ratio conclusions), not sharp constants for R7, a turning-point law, or convergence of probability densities. |

## What the displayed theorems establish

Drasin's introduction (printed pp. 333--334) explicitly credits Karamata's
classical exponential-times-slowly-varying conclusion for a special kernel.
Theorem 1 then proves a general positive-kernel version: from a convolution
ratio it recovers an exponential factor times a function stable under every
fixed translation.  Theorem 4 gives the converse and Lemma 10 strengthens
fixed-shift stability to uniformity on each bounded shift interval.  This is
directly relevant after logarithmic changes of variables: iterated logarithms
and slowly varying factors belong to established Tauberian analysis.

Geluk's p. 235 definition admits a larger `O`-regularly varying class and
equations (7)--(10) together with Theorem 1 provide an Abelian result for a
positive integral-transform kernel.  Theorems 2--5 show that converse and
Laplace--Stieltjes forms were also already studied.  Thus a future extension
of R7 that only replaces `(1+x^2)^gamma` by a regular/slowly varying scalar
factor must be compared to this theory; it cannot claim the generic
regular-variation transform mechanism as original.

## Checked non-inclusion for the displayed R7 claim

Neither recovered theorem supplies all of the following required components:

| required component of the R7 statement | Drasin 1968 | Geluk 1985 |
| --- | --- | --- |
| fixed noncompact Gaussian likelihood with zero line `{y=0}` | no such model | no such model |
| vanishing normal derivative only as `|x| -> infinity` | absent | absent |
| exact critical `epsilon log log(1/epsilon)` constant | absent | absent |
| two-sided tail weights `c_s^(-1)/(c_+^(-1)+c_-^(-1))` | absent | absent |
| joint law in position and exact normal coordinate | absent | absent |
| total-variation convergence of normalized tilted laws | absent | absent |

This table is only a non-inclusion result for the text and theorem pages
actually read.  It does not rule out a corollary obtained by a separate,
nontrivial specialization, another paper, or a monograph result.

## Discovery record and disposition

On 2026-09-14, bounded metadata searches were run through OpenAlex for
`Karamata Tauberian Laplace transform` and `slowly varying Laplace transform`.
The retained responses are `/tmp/r7_openalex_karamata_laplace.json` and
`/tmp/r7_openalex_slow_laplace.json`; the first returned the two recovered
AMS primary sources among many transform/probability results.  The responses
are candidate locators only, not evidence of search exhaustion.

The closest dedicated logarithmic-Laplace texts remain separately audited in
`R7_LOG_TAIL_PRIMARY_TEXT_RECOVERY_20260914.md`.  The present recovery adds
classical regular-variation/Tauberian context, but it does not change the
proper R7 status: **`priority_unverified`**, with no firstness, originality,
or submission-readiness claim.
