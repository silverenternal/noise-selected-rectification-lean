# R7 codimension-two Gaussian escape primary-source recovery (2026-09-15)

Status: **two readable primary theorem texts were checked against the exact
codimension-two family; neither directly includes it.** This is a finite
source-recovery and theorem-scope record. It does not establish an exhaustive
literature result, priority, originality, Q2 status, or submission readiness.

## Exact object and direct-inclusion test

The target is the displayed three-dimensional family in
`manuscript/r2_beta_phase/log_tail_codimension_two_escape_extension.tex`:

```text
F_b(x,y) = exp(-x^2/4) b_s(|x|) y,       y in R^2,
Phi_b(x,y) = |F_b(x,y)|^2/2,
Pi_(b,epsilon)(dx dy) proportional to exp(-Phi_b(x,y)/epsilon^2)
                              phi_1(x) phi_2(y) dx dy,
```

where `s=+` on `x>=0`, `s=-` on `x<0`, and bounded Borel branches satisfy
`0<c0<=b_s<=c1`.  Its literal minimum fibre is

```text
N = R x {0,0}.
```

The proved exact calculation has a scalar evidence asymptotic and sign
marginal: its normalizer has scale `epsilon^2 sqrt(log(1/epsilon))`, and the
sign has the cumulative reciprocal-square branch ratio. Its separately
integrated cumulative-coordinate theorem also gives a joint total-variation
law for `(U_epsilon,F_b/epsilon)` in this exact Borel family. It is not a
joint escape-coordinate theorem for general noncompact fibres.

A recovered source would directly include this result only if a displayed
theorem (or its stated corollary) jointly permits a normalized small-noise or
Laplace probability measure, an unbounded minimum fibre or escaped leading
mass, transverse coercivity that can deteriorate only along that fibre at
infinity, and a conclusion sufficient for the asserted normalized sign or
joint law.
The `epsilon^2 sqrt(log)` scale and bounded Borel two-branch condition are
additional discriminators, not a claim that all four are necessary for every
meaningful comparator.

## Finite discovery record

The following one targeted Crossref metadata query completed on 2026-09-15:

```sh
curl -L --fail --silent --show-error --get 'https://api.crossref.org/works' \
  --data-urlencode 'query.bibliographic=Laplace approximation normalized probability measure manifold maxima' \
  --data 'rows=20&select=DOI,title,author,published,link' \
  -o /tmp/r7_codim2_crossref_20260915.json
sha256sum /tmp/r7_codim2_crossref_20260915.json
```

The retained response has SHA-256
`2a1f778dc72dcc60554b0def132f53ef0f3408ace24d7fbea890696974e23007`.
Its closest recognizable result was Bolthausen (1987), which was already
available in the project as a compact-manifold normalized-law comparator and
was freshly retrieved below.  The remaining lexical hits were approximation,
maxima, or improper-prior titles; none was treated as theorem evidence from
metadata alone.  This bounded query does not support an absence claim.

## Primary theorem 1: normalized compact manifold law

E. Bolthausen, *Laplace Approximations for Sums of Independent Random
Vectors. Part II. Degenerate Maxima and Manifolds of Maxima*, *Probability
Theory and Related Fields* **76** (1987), 167--206, DOI
`10.1007/BF00319983`, was freshly retrieved from

```text
https://link.springer.com/content/pdf/10.1007/BF00319983.pdf
```

The PDF is 40 pages and has SHA-256
`cecc604bbbdf2481da0d10a9211c895d1365f143f1f602e3da6ca28aded9750b`.
The new layout-text extraction has SHA-256
`d443d20e154a3c665a087fdb52b2b1bddf634352aaf854d7274c418e4bb3d82a`.
The underlying primary pages were read previously and are re-identified in
the project record `R7_BOLTHAUSEN_1987_COMPACT_MANIFOLD_NORMALIZED_COMPARATOR_20260914.md`:

| Locator | Statement relevant here | Consequence for codimension two |
| --- | --- | --- |
| Printed pp. 167--169, equations (1.1), (1.3), (1.5)--(1.7) | The paper defines an exponentially tilted, normalized law and obtains compact exponential control. | This is genuine normalized-Laplace context, but has no Gaussian residual `F_b` or tail-degenerate normal coefficient. |
| Printed pp. 203--205, Section 6 and Theorems (6.2)--(6.3) | The maximizing set `M` is nonvoid and compact; the illustrated manifold is the image of a `C^1` unit circle. Theorem (6.3) gives ordinary weak convergence of the tilted law to a law supported on `M`. | It gives a normalized law around a compact manifold, not escaped mass along `N`. |

### Concrete non-instantiation test

Take the admissible constant branches `b_+=b_-=1`. Then
`N=R x {0,0}` is unbounded, while the normal Hessian of `Phi_b` restricted to
the `y` directions is `exp(-x^2/2) I_2`; it is positive at every finite `x`
but has infimum zero along `N`.  Therefore the compact maximizing-set
mechanism read in Section 6 cannot be instantiated by this family.  Even
apart from that failed geometry, the cited conclusion is weak convergence on
a compact limiting set, while the codimension-two theorem is an explicit
normalizer and sign-ratio asymptotic.  No implication from the former to the
latter was read.

## Primary theorem 2: normalized weak convergence at finite or compact minima

C.-R. Hwang, *Laplace's Method Revisited: Weak Convergence of Probability
Measures*, *The Annals of Probability* **8**(6) (1980), 1177--1182, DOI
`10.1214/aop/1176994579`, is a second readable primary normalized-law
comparator.  The project recovered the published scan through the immutable
Wayback capture on 2026-09-15.  Its six-page PDF has SHA-256
`b31a4ce8bbe48cfe628ebbf5e7e41889925b4ebb0bbddf102bed1ded07c61ecf`;
the rendered-page/OCR recovery procedure and page checks are recorded in
`R7_HWANG_1980_FRESH_PRIMARY_REPLAY_AND_CURRENT_SCOPE_AUDIT_20260915.md`.

| Locator | Statement read | Consequence for codimension two |
| --- | --- | --- |
| Printed p. 1179, Theorem 2.1 | The minimum set is a finite set with nonzero Hessian determinants, and the conclusion is an ordinary weak limiting probability. | `N` is a continuum, so this theorem fails before any coefficient calculation. |
| Printed p. 1180, Theorem 3.1 | There are finitely many components, each a compact smooth manifold, with nonzero normal Hessian determinant; the conclusion is ordinary weak convergence on the top-dimensional components. | The single R7 component is the noncompact line `R x {0,0}` and its normal Hessian has no uniform positive lower bound. |

The same constant-branch example above is a finite falsification of both
displayed hypotheses: it has one noncompact component rather than a finite
set or compact manifold, and its transverse determinant is
`exp(-x^2)`, whose infimum along the component is zero.  Hwang consequently
does not supply the `epsilon^2 sqrt(log(1/epsilon))` normalizer, Borel-branch
sign ratio, or an escaped sign law.

## Comparison boundary and disposition

| Feature | Bolthausen 1987 | Hwang 1980 | Exact codimension-two family |
| --- | --- | --- | --- |
| normalized probability object | yes | yes | yes |
| minimum geometry read | compact maximizing manifold | finite set or compact manifold | noncompact line |
| transverse coefficient at infinity | no checked tail-degenerate mechanism | no checked tail-degenerate mechanism | positive at finite base points, tends to zero at infinity |
| conclusion read | compact-support weak law | ordinary weak law | exact evidence, sign marginal, and exact-family cumulative-coordinate joint TV |
| `epsilon^2 sqrt(log)` / Borel sign iff | not read | not read | proved only for the displayed family |

These two primary sources are close, respectively, on normalized manifold
limits and normalized Laplace weak convergence.  Their displayed compactness
hypotheses fail on an explicit admissible member of the present family, and
their conclusions do not state the claimed codimension-two calculation. This
is a theorem-level non-inclusion for the pages checked. It is not evidence
that no direct noncompact theorem exists, and it does not justify a novelty,
priority, or submission claim.

The codimension-two source gate remains **open**.  The current appropriate
status is **`priority_unverified`** pending an independent audit of this
record and recovery of a source that more nearly joins noncompact minimum
geometry, tail degeneration, and normalized escape behaviour.
