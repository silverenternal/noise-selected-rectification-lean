# G1 Watanabe 2022 singular-learning primary audit — 2026-09-24

Status: **passed at the named comparator scope; no priority claim.**

## Frozen source

- Sumio Watanabe, *Recent Advances in Algebraic Geometry and Bayesian
  Statistics*, arXiv:2211.10049v1 [math.ST], 18 November 2022.
- Repository-root-relative PDF:
  `output/pdf/watanabe_2211.10049.pdf`, 29 pages,
  SHA-256 `73c74fce901c346f3d910b395de8e31701ebef9155df1d444b18b1ede5b62a47`.
- Repository-root-relative text extraction:
  `output/pdf/watanabe_2211.10049.txt`, SHA-256
  `1669a9994088bd3011e0eb32b99b0771c03231b89a1120ecf50a7992f4bf6431`.
- The inspected result is headed literally **Hironaka Resolution Theorem**
  and is unnumbered. The compact analytic setup is on printed p. 9; the
  theorem heading, statement, and equations (28)--(29) are on printed p. 10.
  Calling it a numbered theorem would invent a locator absent from the source.

The PDF endpoint supplied the archived bytes. Timeouts at export/source/abs
endpoints are access failures only and are not evidence about theorem scope.

## Exact source hypotheses and conclusions

Section 3 assumes on printed p. 9 that `Theta` is a compact subset of `R^d`
with nonempty interior and that `L(theta)` is analytic on an open
neighbourhood of `Theta`. Its minimizer set `Theta_0` is the analytic zero set
of `L(theta)-L(theta_0)`.

The named theorem on printed p. 10 supplies a compact subset `M` of a
`d`-dimensional analytic manifold and a proper analytic map `g : M -> Theta`.
In finitely many local coordinates it gives the normal-crossing identities

```
K(g(u)) = u^(2k),
pi(g(u)) |g'(u)| = b(u) |u^h|,
```

with `b(u)>0`; compactness and properness are then used to reduce integration
to a finite sum of local-coordinate integrals.

For the empirical conclusions, equation (38), printed p. 15, assumes the
relatively finite variance inequality

```
integral q(x) f(x,theta)^2 dx <= c_0 K(theta).
```

Equations (44)--(45), printed p. 16, give the normal-crossing population and
empirical losses. Equations (48)--(50), printed p. 17, give the
renormalized-posterior representation and its moment correspondence.
Equations (52)--(53), printed p. 18, give the free-energy expansion with RLCT
`lambda` and multiplicity `m`.

## Four implication tests against exact NSR-S

| Direction | Verdict | Typed reason |
| --- | --- | --- |
| NSR-S hypotheses imply the Watanabe hypotheses | **No in general** | NSR-S permits a noncompact, countable, mixed-codimension physical allocation. Those assumptions do not produce the compact analytic parameter set, compact resolved manifold, proper analytic resolution, finite coordinate family, iid empirical process, or relatively finite variance condition used here. |
| Watanabe hypotheses imply NSR-S hypotheses | **No** | A compact proper normal-crossing resolution and RLCT data do not construct the literal `F`-derived nonproper physical allocation, canonical ownership, physical cell budget, or `G_q` required by NSR-S. |
| Watanabe conclusions imply the NSR-S conclusion | **No** | The renormalized posterior identities and free-energy/RLCT asymptotics in (48)--(53) do not state the NSR-S ambient bounded-Lipschitz countable mixture on the literal physical space. |
| NSR-S conclusion implies the Watanabe conclusions | **No** | The NSR-S ambient BL limit supplies neither the normal-crossing empirical representation nor the RLCT and free-energy formulae (52)--(53). |

These are implication verdicts between the displayed typed
hypothesis/conclusion packages. They are not counterexamples to every
possible extension of either theory and do not constitute a literature
exhaustion.

## Disposition

The singular-learning/Laplace comparator row is now `passed_scoped`: a
versioned primary source, exact named theorem/page/equation locators,
hypotheses, conclusions, and all four implication directions are locally
replayable. This is a scope distinction only. It neither proves historical
priority nor exhausts singular-learning literature. Full G1 remains
`in_progress` because the literal G1-2 geometric implication and the priority
gate remain open.
