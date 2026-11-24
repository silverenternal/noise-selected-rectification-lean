# Independent audit: Watanabe 2022 singular-learning comparator

**Date:** 2026-09-24  
**Disposition:** `passed_scoped`; G1-2, full G1, and priority remain open.

## Primary identity and local replay

The repository-root-relative artifacts

```text
output/pdf/watanabe_2211.10049.pdf
output/pdf/watanabe_2211.10049.txt
```

replay the recorded SHA-256 values

```text
73c74fce901c346f3d910b395de8e31701ebef9155df1d444b18b1ede5b62a47
1669a9994088bd3011e0eb32b99b0771c03231b89a1120ecf50a7992f4bf6431
```

The first rendered page identifies Sumio Watanabe, *Recent Advances in
Algebraic Geometry and Bayesian Statistics*, arXiv:2211.10049v1 [math.ST],
18 November 2022. `pdfinfo` reports 29 A4 pages and no encryption.

## Printed-page and equation replay

Pages 1, 9--10, and 14--18 were rendered to PNG and visually inspected in
addition to checking the saved layout text.

- Printed p. 9 states the compact `Theta subset R^d`, nonempty-interior, and
  analytic-neighbourhood setup.
- Printed p. 10 contains the literal unnumbered heading **Hironaka Resolution
  Theorem**, its compact resolved set/proper analytic map conclusion, and
  equations (28)--(29).
- Printed p. 15 contains the relatively finite variance condition (38).
- Printed p. 16 contains the normal-crossing population and empirical loss
  representations (44)--(45).
- Printed p. 17 contains the renormalized-posterior identities (48)--(50).
- Printed p. 18 contains the RLCT/free-energy formulae (52)--(53).

Thus the earlier phrasing that placed the theorem heading on pp. 9--10,
equation (38) on p. 14, or (48)--(50) on pp. 16--17 was imprecise. The
primary audit, gate audit, executable script description, and generated
snapshot were corrected to the locators above.

## Four implication verdicts

The four verdicts in
`G1_WATANABE_2022_SINGULAR_LEARNING_PRIMARY_AUDIT_20260924.md` agree with the
displayed source and the frozen NSR-S target:

1. NSR-S hypotheses do not imply the source's compact analytic parameter,
   finite proper-resolution, iid empirical-process, and relatively finite
   variance package in general.
2. The Watanabe package does not imply the literal residual-derived NSR-S
   allocation, ownership, `G_q`, and physical-cell budget package.
3. The renormalized posterior and RLCT/free-energy conclusions do not imply
   the NSR-S ambient bounded-Lipschitz countable-mixture conclusion.
4. The NSR-S ambient bounded-Lipschitz conclusion does not imply the source's
   normal-crossing representation or RLCT/free-energy conclusions.

These are scoped implication failures between the displayed typed packages,
not a claim that every extension of singular learning has been excluded.

## Audit-script root

`scripts/NSRPhase00_01Audit.py` resolves `repo` from its own location. It
checks Minea--Păltănea artifacts relative to the project root and Watanabe
artifacts relative to the repository root. This asymmetry is intentional and
matches the files currently on disk. A fresh replay verifies both Watanabe
hashes and retains:

```text
singular_learning_laplace = passed_scoped
source_replay_boundary = source_limited
priority = priority_unverified
```

The comparator closes only its named Phase-01 row. It does not promote
G1-2, historical priority, full G1, or submission readiness.
