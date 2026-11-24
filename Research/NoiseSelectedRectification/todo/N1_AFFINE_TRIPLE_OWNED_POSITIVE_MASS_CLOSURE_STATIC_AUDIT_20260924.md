# N1 affine triple-owned positive-mass closure — static audit (2026-09-24)

Scope: second-stage N1/G2 affine programme only. QTDS and the earlier JMAA
manuscript are excluded.

## Result

`N1AffineTripleOwnedPositiveMassClosure20260924.lean` removes the external
`hpos` argument from the concrete triple-owned global caller by proving it
from the literal current objects.

The proof does not reorder the existing family. It:

1. exhibits a nonempty safe core at canonical child zero using the centre of
   its positive-radius source ball (there are no earlier sources at index
   zero);
2. uses the exact joint-image cover to obtain an anchored row containing that
   centre;
3. obtains a nonempty triple tube candidate from the active pair's countable
   physical-tube cover;
4. chooses the least nonempty candidate in the already fixed `Nat` encoding;
5. proves all earlier candidates are empty, so `disjointifyCover` preserves
   that whole candidate literally;
6. identifies the preserved candidate with the same active
   `affineCoreTubeTotalCOVData.cell`;
7. proves the child-independent corrected density is measurable and strictly
   positive and hence has positive mass on this nonempty open square;
8. supplies the resulting owned-restriction positivity to
   `affineCoreTube_ownedRestriction_global_COV`.

The reusable designated-first middleware is:

```lean
pairOwnedC1Cell_eq_candidate_of_earlier_empty
```

It states the exact minimal condition: a designated candidate survives
literally when every predecessor in the fixed `Nat.pair` encoding is empty.
The theorem `exists_pairOwnedC1Cell_eq_candidate_of_exists_nonempty` then
manufactures such a designation by taking the least nonempty encoded
candidate.  For the concrete triple family, even the apparent nonempty
active/core premise is derived internally from the child-zero source centre
and the registered exact joint-image cover.

The final exported caller is:

```lean
affineCoreTube_ownedRestriction_global_COV_without_hpos
```

Its remaining substantive premise is the already isolated analytic active
subset-COV family `HasAffineCoreTubeActiveCOV`; positivity is internal.

## Literal-object audit

- candidate family: unchanged `affineCoreTubePairCandidate`;
- ownership: unchanged `pairOwnedC1Cell` / `disjointifyCover`;
- encoding: unchanged `encodeAffineCoreTubeTriple` and `Nat.pair`;
- active view: unchanged `activeAffineCoreTubeCOVData`;
- total view: unchanged `affineCoreTubeTotalCOVData`;
- corrected measure: unchanged
  `AffineAlignedNormalTubeCOVData.correctedExplicitCellMeasure`;
- owned restriction: unchanged `Measure.restrict` to
  `affineCoreTubeOwnedCell`.

No set, map, density, child, or measure is transported to a merely
propositionally analogous object.

## Status

Root repaired imports, classical `Nat.find` elaboration and the inactive
dependent branch, then replayed with `lake env lean`.  The module passes with
only `propext`, `Classical.choice`, and `Quot.sound` and is registered.
