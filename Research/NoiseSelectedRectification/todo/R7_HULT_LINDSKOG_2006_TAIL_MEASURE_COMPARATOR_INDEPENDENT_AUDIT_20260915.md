# Independent audit: Hult--Lindskog normalized tail-measure comparator (2026-09-15)

Status: **passed as a bounded primary-source comparison.** It establishes no
priority, firstness, generalization, Q2 status, or submission readiness for
R7.

## Independently recovered source

The publisher URL
<https://doiserbia.nb.rs/ft.aspx?id=0350-13020694121H> returned a 20-page
PDF whose metadata and first page identify

```text
H. Hult and F. Lindskog,
Regular variation for measures on metric spaces,
Publications de l'Institut Mathematique 80(94) (2006), 121--140.
DOI 10.2298/PIM0694121H.
```

The independently retained file and text extraction are

```text
/tmp/r7_hult_lindskog_2006.pdf
  sha256 43d7324b2b4307b59eefa58cbd4c0134da506250d42ed9e21a2a260fceeca16a
/tmp/r7_hult_lindskog_2006.txt
  sha256 e7b75fe436d707e2caec5dd15f82021175b92059ecbbee2a40eeebba89271ba0
```

The theorem page was checked from both the PDF rendering and the extraction:
printed p. 127, PDF p. 7, begins after Definition 3.2 and contains Theorem
3.1.  The source defines regular variation for a probability measure through
the scaled fixed measure `P(n dot)`; in Theorem 3.1, condition (iii) is

```text
nu(tE)^(-1) nu(t dot) -> mu(dot) in M0 as t -> infinity,
```

for one tail set `E`, and part (b) says that conditions (i)--(v) are
equivalent.  The source then states on printed p. 128 that the sets
`V_{u,S} = {x: |x|>u, x/|x| in S}` form a convergence-determining class when
the limiting boundary is null, and Theorem 4.1 gives a sufficient test for
the measure convergence from their limits.

## Scope check against the R7 proposition

| audit question | source fact | consequence |
| --- | --- | --- |
| Does the source contain normalized probability-tail convergence? | Yes, Theorem 3.1(iii) normalizes the scaled measure by one tail-event mass. | It is legitimate probability-limit context, closer than a scalar convolution theorem. |
| Does it yield two fixed branch weights? | Yes only as a consequence of `M0` convergence on boundary-null angular/tail sectors, via the source's convergence machinery. | It supplies a sufficient tail-regularity route for fixed sectors. |
| Does it state R7's iff for two arbitrary cumulative reciprocal masses? | No. The source's iff is between regular-variation formulations for one fixed measure. | It cannot replace the R7 algebraic iff. |
| Does it cover a noise-indexed posterior family? | No. Its scaling is `nu(t dot)` for one measure `nu` on a cone. | The R7 cutoff family is not an instance from the displayed theorem alone. |
| Does it permit R7's bounded Borel block example? | No theorem text removes the regular-variation convergence premise. | The example with oscillating individual branch means cannot be represented as covered merely from its stated bounds. |
| Does it provide Gaussian zero fibres, degenerating normal scale, or joint TV? | No such objects or conclusions occur in the checked theorem pages. | No R7 physical-model or joint-law conclusion follows. |

The comparison therefore has a precise boundary: Hult--Lindskog is direct
precedent for normalized tail-measure limits and sector weights under its
regular-variation hypotheses, while the R7 proposition proves a separate
sign-marginal iff for the stated exact Gaussian family without such a premise.
This does not determine whether another source covers R7.

## Replay commands

```sh
curl -L --retry 2 --connect-timeout 15 --max-time 60 \
  'https://doiserbia.nb.rs/ft.aspx?id=0350-13020694121H' \
  -o /tmp/r7_hult_lindskog_2006.pdf
pdfinfo /tmp/r7_hult_lindskog_2006.pdf
pdftotext -layout /tmp/r7_hult_lindskog_2006.pdf /tmp/r7_hult_lindskog_2006.txt
pdftotext -f 7 -l 7 -layout /tmp/r7_hult_lindskog_2006.pdf -
sha256sum /tmp/r7_hult_lindskog_2006.pdf /tmp/r7_hult_lindskog_2006.txt
```

The comparison source record is
`R7_TWO_SIDED_SIGN_RATIO_PRIMARY_COMPARISON_20260915.md`.  It retains
Drasin only as scalar Tauberian context and makes no priority assertion.
