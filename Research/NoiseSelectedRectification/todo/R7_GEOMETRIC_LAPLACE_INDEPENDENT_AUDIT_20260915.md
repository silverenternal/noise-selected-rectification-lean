# Independent audit: R7 geometric-Laplace comparator (2026-09-15)

Status: **passed as a bounded primary-text audit.**  This record checks the
primary-comparator record
`R7_GEOMETRIC_LAPLACE_PRIMARY_COMPARATOR_AUDIT_20260915.md` against the
recovered PDF.  It establishes neither an exhaustive search nor priority,
originality, Q2 status, or submission readiness.  R7 remains
`priority_unverified`.

## Bytes and bibliographic identity

The audited file is
`/tmp/r7_geometric_laplace_2212.04376.pdf`.  It is an unencrypted, 47-page,
letter-size PDF, with SHA-256

```text
ca977c7d210d43b093f4122712563e02ca9f9e6e81dea4332e520b769588152d
```

Its title page identifies it as *A geometric Laplace method*, by Flavien
Léger and François-Xavier Vialard, `arXiv:2212.04376v1 [math.DG] 8 Dec 2022`,
dated 9 Dec 2022.  This proves the preprint identity used in the primary
record.  The later journal citation is not inferable from these preprint bytes;
it was separately cross-checked on 2026-09-15 against the Crossref record for
DOI `10.2140/paa.2023.5.1041`, which gives the same title and authors,
*Pure and Applied Analysis* 5(4) (2023), 1041--1080, online 15 Dec 2023.

## Exact hypotheses read

The following was read from the rendered primary PDF (printed pp. 18--20 and
26--28); layout-preserving text extraction was used only to locate it.

| Source location | Exact material relevant here | Audit result |
| --- | --- | --- |
| Assumption 3.1, printed pp. 18--19 | `X,Y` are open subsets of `R^d`; the zero set is the graph `(x,y(x))` of a `C^3` diffeomorphism onto its image; one fixed `delta>0` supplies all balls `B(y(x),delta)`; `u` is `C^6` on that tube.  Part (v) requires one `lambda>0` with `u(x,y') >= lambda |y'-y(x)|^2/2` throughout the tube and `u(x,y') >= lambda delta^2/2` outside it. | The primary record accurately identified a fixed global normal quadratic constant and exterior gap. |
| Assumption 4.1, printed p. 26 | `u in C^6(R^d)`, `|D^k u| in L^infty` for `3<=k<=6`, and there are `lambda>0,x_*` with `u(x_*)=0` and `u(x)>=lambda|x-x_*|^2/2` for every `x`. | The displayed bound indeed forces a unique minimizer, as the next sentence in the source says. |
| Assumption 4.2, printed p. 27 | A measurable nonnegative `u` on open `X`, a zero `x_*`, a ball `B(x_*,delta) subset X`, `C^6` regularity there, and the fixed bounds `u(x)>=lambda|x-x_*|^2/2` on the ball and `u(x)>=lambda delta^2/2` on `X\\B`. | The primary record correctly describes the local fixed quadratic and exterior-positive-gap requirements.  The source also gives the alternative: `D^2u(x_*) >= lambda Id` plus a strictly positive lower bound outside the ball. |

## Exact conclusions read

Theorem 3.1 (printed pp. 19--20) is a quantified first-order expansion, for
every `epsilon>0`, of the scaled **integral**

```text
(2 pi epsilon)^(-d/2) integral_{X x Y} exp(-u/epsilon) dr.
```

It has an `epsilon^2 R(epsilon)` remainder, under the stated regularity of
the volume form `r`.  Its following interpretation says that the scaled
measure `(2 pi epsilon)^(-d/2) exp(-u/epsilon) m-tilde` converges to a
distribution on `Sigma`, explicitly noting convergence against compactly
supported smooth tests (and in an unspecified dual Sobolev space).

Theorem 4.1 (printed pp. 26--27) and Corollary 4.2 (printed pp. 27--28) are
the corresponding quantitative point-minimum integral expansions.  Neither
Theorem 3.1 nor these point-minimum results state a normalized posterior,
an escape-coordinate transformation, or total-variation convergence.  Thus
the primary record's phrase “unnormalized Laplace integral” is correctly read
as a description of the stated object, not a claim that its measures cannot be
normalized in another argument.

## Direct R7 non-instantiation

The R7 object tested in the current primary-source records has zero set
`N_R7 = R x {0}` and phase

```text
Phi_alpha(x,y) = exp(-x^2) (1+x^2)^(2 alpha) y^2 / 2.
```

At every finite `x` its normal coefficient is positive, but for the
constant-coefficient member relevant to the comparison its infimum along the
noncompact zero line is zero.  Consequently no fixed positive `lambda` can
satisfy Assumption 3.1(v)'s tube inequality: taking `y'` nonzero and fixed
would require

```text
exp(-x^2) (1+x^2)^(2 alpha) >= lambda
```

for every `x`, whereas the left side tends to zero.  This is a literal failure
of the displayed source hypothesis.  Independently, R7 has infinitely many
zero-phase points outside every fixed ambient ball, so it cannot meet the
strict exterior gap in Assumption 4.2(iv); and its full zero line prevents the
unique-minimizer conclusion forced by Assumption 4.1(ii).

This establishes only non-instantiation of these displayed theorems by R7.
It does not exclude the possibility that another result in this paper or a
different source treats a related noncompact degenerating-coercivity regime.
