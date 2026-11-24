# G1-2 literal `G_q` to physical slice-charge bridge audit

Date: 2026-09-14

Status: **blocked at section-controlled measurable redistribution.** The
previous arbitrary-Borel allocated-cell comparison is false and is retired as
a target rather than treated as an unproved geometric lemma.

The attempted finite-head ambient-exhaustion predecessor is additionally
`failed` without a new residual-gap or a.e.-null-complement theorem; see
`G1_2_AMBIENT_HEAD_FINITE_RECTANGLE_EXHAUSTION_AUDIT_20260914.md`. The
restricted finite rectangle reassembly remains valid, but it cannot discard
the potentially non-null ambient complement.

## Scope checked

This audit rechecked the current literal-charge route rather than the retired
fixed-physical-majorant route.

1. `P2NSRSCanonicalSliceCharge.lean` derives summability of the literal
   allocated Hausdorff charges from the one
   `HasClosedGridIntrinsicGqBudget`.
2. `P2NSRSCanonicalSliceTailTransfer.lean` turns a valid uniform local charge
   inequality into a parameter-uniform tail estimate.
3. `P2ActualPhysicalChargePrelude.lean` gives the required eventual
   physical-mass-to-literal-slice-charge inequality on one F-derived local
   rectangle.
4. `P2NSRSCanonicalBorelSubcellCOV.lean` and
   `P2NSRSCanonicalSubcellFubini.lean` establish Borel image, ambient square
   COV, and raw product Fubini for an arbitrary Borel subcell of one canonical
   source.

All four focused builds pass from the Lake root. The printed declarations have
only `propext`, `Classical.choice`, and `Quot.sound` in their axiom reports.

## Smallest unproved obligation

The earlier proposed relative normal-fibre restriction for **every** Borel
ambient subcell `B` is false. An allocated subcell can have positive normal
thickness and empty zero trace, so no positive physical Gaussian mass can be
bounded by the zero charge of `B intersect zeroFibre`. The exact
finite-dimensional falsification and valid replacement target are in
`G2_2_RELATIVE_NORMAL_FIBRE_HAUSDORFF_COAREA_BLUEPRINT_20260914.md`.

The smallest remaining comparison must be stated only for a redistributed
piece with a selected base tangent set controlling every normal section:

```text
epsilon^(-normalRank) * integral_piece physicalLikelihood(epsilon)
  <= C * integral_selectedBaseSlice liveGq dHausdorff.
```

The proof must first construct a measurable, exact, single-charge
redistribution of the ambient allocation into F-derived product rectangles.
For each piece its coordinate pullback must have all normal sections bounded
by one chosen tangent base set. It can then disintegrate physical chart mass
over normal fibres and identify that base by the literal Hausdorff
restriction. The actual nonlinear chart Jacobian and Gaussian-prior factor
must remain explicit. `C` must be uniform for the intended tail family, or
its variation must be absorbed once in the literal `G_q` density.

Only after this redistribution-backed theorem can the canonical slice tail
transfer close the countable bookkeeping.

## Exact dependencies

```text
P2NSRSNearLevelPhysicalAllocation
  -> Borel, disjoint allocated cells and selected owner source
P2NSRSNearLevelFrozenGramInterface
  -> allocated zero slice = cell intersect labelled stratum
P2NSRSCanonicalBorelSubcellCOV
  -> Borel chart image and ambient square COV on B
P2NSRSCanonicalNormalTangentSections
  -> Borel product pullback and named tangent sections
P2NSRSCanonicalSubcellFubini
  -> raw-product Fubini on that pullback
P2ActualPhysicalChargePrelude / P2ActualPhysicalIntrinsicLimit
  -> physical-to-Hausdorff comparison on a deliberately chosen rectangle
section-controlled normal-thickening inequality
  <- derived measurable redistribution with single-use charge accounting
  -> P2NSRSCanonicalSliceCharge
  -> P2NSRSCanonicalSliceTailTransfer
```

The valid replacement theorem cannot currently be assembled from the
preceding nodes: ambient square COV gives a full-dimensional determinant
formula, while the target needs a normal-fibre/Hausdorff formula on a
selected section-controlled base. The missing predecessor is measurable
redistribution, not a theorem that Borelness alone could supply.

## Falsification test

Instantiate any proposed same-cell theorem with a positive-volume allocated
cell whose literal allocated zero slice is empty. Such a theorem would imply
a nonzero physical Gaussian mass is at most zero. This is formally ruled out
by
`P2NSRSEmptySliceDomination.no_ownSlice_domination_of_empty_slice`.

Consequently a valid proof must first redistribute ambient allocation into
F-derived local rectangles with an exact measurable reassembly, a
section-controlled base, and non-overlapping charge accounting. It must
reject any argument that assigns an entire stratum charge to every descendant
rectangle, treats ambient square COV as coarea, or omits the tail coefficient.

## Why the false target is retired

The Borel pullback/Fubini atom is already present in
`P2NSRSCanonicalSubcellFubini.lean`; finite same-cell charge bookkeeping is
already present in `P2NSRSCanonicalFiniteHeadCharge.lean`. A declaration with
only arbitrary-Borel premises would assert the false statement above. A
declaration that adds section domination or a redistribution witness as a bare
final-theorem premise would merely restate the missing bridge. The next
admissible Lean atom is the generic product section-domination inequality,
which is mathematically valid but does not promote G1-2/G2-2.
