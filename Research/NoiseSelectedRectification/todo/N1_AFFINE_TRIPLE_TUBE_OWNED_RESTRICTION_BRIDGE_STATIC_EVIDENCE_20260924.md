# N1 affine triple-tube owned-restriction bridge: static evidence

## Scope and status

This is second-stage N1/G2 work only.  It does not use or count QTDS or the
previous JMAA submission.

Lean draft:

`Research/NoiseSelectedRectification/N1AffineTripleTubeOwnedRestrictionBridge20260924.lean`

Status: **static draft; root replay required**.  Per delegation instructions,
this agent did not run Lean or Lake.

## Literal bridge obtained

The global triple `(old row, child, local number)` is encoded losslessly as

```text
(Nat.pair oldRow child, localNumber) : ℕ × ℕ.
```

Both inverse laws are proved.  Thus the existing pair-indexed least-owner
machinery can be applied without dropping or identifying any index.  The
module constructs:

- `affineCoreTubePairCandidate`, the unchanged triple candidate under this
  encoding;
- `affineCoreTubeOwnedCell`, its literal least-index owned cell;
- measurability, pairwise disjointness, and equality of the owned and
  candidate unions;
- `activeAffineCoreTubeCOVData`, whose cell is proved literally equal to the
  same active encoded triple candidate, together with the resulting owned
  cell containment;
- `affineCoreTubeAEOwnedCover`, a genuine
  `PairIndexedC1AEOwnedCover` of the two-dimensional tube union.

The local predicate in this last structure is `True` on purpose.  It records
only the now-closed set/measure ownership layer and does not pretend that the
remaining all-child analytic integral COV has been produced.

## Exact obstruction to the old caller

The old `ae_owned_global_live_posterior` asks for

```text
C.cell p = (P p).cell
```

at every `p`.  This is stronger than least-index ownership permits.  Two
separate failures are visible.

1. If a triple's core cross-image is empty, its candidate and owned cell are
   empty.  Every `AffineAlignedNormalTubeCOVData.cell` is nonempty because its
   stored square radius is positive.  The theorem
   `inactive_triple_not_full_live_cell` proves the resulting contradiction.

2. At an active index, least-index ownership removes all overlap with earlier
   candidates.  Hence the owned cell equals the full tube only when no such
   part remains.  This equality is not supplied by the countable tube-cover
   theorem and should not be assumed.

Consequently the current triple family cannot instantiate the old caller's
`hcell` for all pair indices.  This is a typed, geometric obstruction rather
than a missing coercion or reindexing lemma.

## Strongest exact corrected component

The module defines

```text
affineOwnedCorrectedRestriction P prior epsilon p =
  ((P p).correctedExplicitCellMeasure prior epsilon).restrict
    (affineCoreTubeOwnedCell p).
```

`AffineTripleOwnedCorrectedRestrictionFamily` packages a view, the audited
containment of each owned cell in that view's cell, and components definitionally
equal to these restrictions.  This component is supported on the literal
owned cell.  The theorem
`affineOwnedCorrectedRestriction_eq_full_of_ae_mem` identifies the precise
additional fact needed to recover the old caller's full corrected measure:
the full corrected tube measure must be almost everywhere concentrated on
the owned cell.  For overlapping positive-density open tubes this is a real
zero-loss condition, not a definitional equality.

The next global consumer should therefore be parameterized by these owned
restrictions and push each restriction through the selected map.  It should
not require owned cells to equal the original positive-radius tube cells.
The remaining analytic proof is a restriction-stable all-child COV theorem
for these exact owned subsets.

## Verification status

Root repaired only elaboration and namespace issues, preserving the literal
restriction and inactive-index obstruction.  Focused `lake env lean` replay
passed with only `propext`, `Classical.choice`, and `Quot.sound`; the module
is registered.  The next global caller must consume owned restrictions rather
than demand equality with every full positive-radius tube.
