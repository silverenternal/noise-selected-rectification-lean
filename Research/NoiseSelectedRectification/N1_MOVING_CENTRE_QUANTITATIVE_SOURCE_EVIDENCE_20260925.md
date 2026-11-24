# Moving-centre quantitative source audit (2026-09-25)

## Literal selected-source result

The current strict inverse-function construction does not expose enough
joint information to prove `HasOpenRankSelectedChartSourceGraph`, including
after restricting centres to a fixed-rank piece.

`rankSelectedOrthogonalProductChart` ultimately uses
`HasStrictFDerivAt.toOpenPartialHomeomorph`.  Its source is definitionally a
`Classical.choose`d open approximation neighborhood.  The API proves for each
centre separately that this set is open and contains its centre.  It gives no
continuity, lower-semicontinuity, monotonicity, or naturality of the selected
set as the centre changes.

The new theorem

```text
not_isOpen_pointwiseOpenNonopenGraph
```

kernel-checks the exact logical obstruction.  It constructs a family of
open subsets of `Real`, each containing its indexing centre, whose
centre--point incidence graph is not open.  Hence the pointwise conclusions
exported by the selected strict-IFT source cannot imply the requested joint
graph property.  Fixed rank controls the derivative subspaces but does not
add a theorem about the `Classical.choose`d neighborhoods.

## Quantitative replacement

The new structure

```text
ContinuousRankSelectedChartSourceRadius data hclean alpha
```

records a positive continuous radius on the centre piece and proves that its
moving ball lies in the literal selected chart source.  From it:

- `quantitativeRankSelectedChartSourceGraph` is the canonical incidence graph
  `dist z x < radius x`;
- `isOpen_quantitativeRankSelectedChartSourceGraph` proves that graph open;
- `quantitativeRankSelectedChartSourceGraph_subset_selectedSourceGraph`
  embeds it in the actual selected IFT source graph;
- `QuantitativeFixedGridSourceLayer` is the closed centre layer where the
  reciprocal grid radius fits inside the continuous source radius; and
- `fixedGrid_source_subset_of_mem_quantitativeLayer` proves the literal source
  inclusion required by the existing fixed-grid certificate.

The final theorem

```text
isReciprocalGridCanonicalOwnedCOVCell_of_quantitativeSource
```

combines this quantitative source condition with the unchanged determinant,
slice-recognition, and ownership clauses to construct the exact existing
`IsReciprocalGridCanonicalOwnedCOVCell`.  Thus downstream fixed-grid consumers
need no new certificate type.

## Earliest remaining declaration

The missing analytic declaration is now strictly smaller and quantitative:
construct `ContinuousRankSelectedChartSourceRadius` on the desired fixed-rank
piece.  This may come from a parameterized quantitative inverse-function
theorem or from an explicit local chart construction.  It cannot be obtained
from the present pointwise selected-source facts alone.

Proving that radius requires joint fixed-rank control of the derivative
splitting and a uniform inverse estimate.  Proving openness of the literal
selected-source graph would instead require a new naturality theorem for the
specific `Classical.choose`d Mathlib source.

## Kernel check

Command:

```sh
lake env lean \
  Research/NoiseSelectedRectification/N1MovingCentreQuantitativeSource20260925.lean
```

All printed declarations report:

```text
depends on axioms: [propext, Classical.choice, Quot.sound]
```

There is no `sorryAx` or custom axiom.  No registry or ledger file was
modified.
