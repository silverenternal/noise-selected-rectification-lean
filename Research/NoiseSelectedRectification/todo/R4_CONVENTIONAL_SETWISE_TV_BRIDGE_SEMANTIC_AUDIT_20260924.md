# R4 conventional setwise-TV bridge semantic audit — 2026-09-24

## Status

**Lean atom passed; global registration pending.**

The earlier blocked audit was accurate before global prior nonnegativity and
probability-density certificates were available.  The new module bypasses the
missing general Jordan-variation theorem by proving the probability-density
case directly.

## Exact object proved

`measureEventDiscrepancies μ ν` is the set of real numbers

```text
|μ.real S - ν.real S|
```

over measurable `S`.  Its `sSup` is therefore the conventional
supremum-over-events total variation convention used for probability laws.
For the two `withDensity` measures constructed from nonnegative mass-one
densities, Lean proves that this `sSup` equals `r4DensityTV`.

## Literal R4 closure

`r4_conventional_setwiseTV_le_selected_theta` consumes:

- `rawProbabilityDensityCertificate`;
- `selectedProbabilityDensityCertificate`;
- explicit measurability of both normalized R4 densities;
- `r4DensityTV_le_selected_theta`.

The raw and selected maps, normalizers, kernel `h`, selected-contact weight,
separation `L`, scale `δ`, exponents `m,n`, and Hölder exponent `α` are
definitionally the same as in those dependencies.  The theorem adds the
manuscript premise `∀x, 0 ≤ ρ x`, which is necessary to construct probability
measures.

## Remaining boundary

This module does not prove a general equivalence between
`SignedMeasure.totalVariation`, `VectorMeasure.variation`, and event
suprema.  That general API question is no longer required for the R4
probability-law conclusion.  Lake registration, trusted-boundary replay,
coverage, and ledger updates remain integration tasks.
