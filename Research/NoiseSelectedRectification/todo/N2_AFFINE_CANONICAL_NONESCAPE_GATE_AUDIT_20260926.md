# N2 affine canonical nonescape gate audit (2026-09-26)

## Exact gate

`N2WithinCellAffineGap20260926.lean` proves that an actual affine allocated
cell has a zero-residual point outside its own selected chart image, and hence
that no positive within-cell residual or energy gap holds uniformly. Its
theorems `affine_exists_zeroFibre_in_withinCell_gap`,
`affine_no_uniform_positive_withinCell_gap`, and
`affine_no_uniform_positive_withinCell_energy_gap` all take the literal
`HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton ...` witness. The
nonempty zero fibre is immediate for the affine sheet; the nonescape witness
is the remaining conditional premise.

The predicate in `P2NSRSCanonicalPhysicalRegion.lean` requires

```text
exists level > 0, forall z,
  norm (affineSheetNSRSSkeleton.residual z) < level ->
  z in canonicalPhysicalRegion affineSheetNSRSSkeleton ...
```

The region is the union of the *literal least reciprocal-grid canonical
owned-COV source balls*, so an explicit affine chart or a newly defined tube
cannot be substituted for it.

## Available producer chain

`G2_2AffineSheetCanonicalNonescapeBridge20260923.lean` proves
`affineSheet_hasCanonicalNearLevelNonescape_of_uniform_grid`: one natural
index `n` whose actual `IsReciprocalGridCanonicalOwnedCOVCell` certificate
holds at **every** affine-sheet centre suffices. Its residual-capture proof
then gives the explicit level `1 / ((n + 1) * sqrt 2)`.

`G2_2AffineCanonicalCellTranslationMiddleware20260924.lean` proves
`affineSheet_hasCanonicalNearLevelNonescape_of_certificateTransport`:
transporting a complete certificate from the sheet origin to every horizontal
translate at the *same* index supplies that uniform grid certificate.

`G2_2AffineCanonicalCertificateSourceTransport20260924.lean` narrows this
premise exactly. `affineSheet_isReciprocalGridCanonicalOwnedCOVCell_of_source_subset`
constructs all affine certificate fields from the single inclusion

```text
ball q (1 / (n + 1)) subset
  (rankSelectedOrthogonalProductChart ... q).source.
```

`hasAffineReciprocalGridCertificateTransport_iff_sourceBallTransport` proves
that full certificate transport is equivalent to transport of this inclusion
for the *actual* selected source, at the same `n`. Finally,
`affineSheet_hasCanonicalNearLevelNonescape_of_sourceBallTransport` consumes
that exact premise. There is no outstanding determinant, derivative,
ownership, or residual-capture field in this chain.

## Quantifier and selected-source gap

`exists_reciprocalGridCanonicalOwnedCOVCell` and
`exists_affineSheet_selectedSource_ball` give, for each sheet centre `q`,
some valid index `n_q` and some positive source radius `r_q`. They have the
form `forall q, exists n_q`; the producer needs `exists n, forall q`.
The affine sheet is noncompact, so finite-subcover reasoning does not close
this gap.

The actual source arises from Mathlib's
`HasStrictFDerivAt.toOpenPartialHomeomorph` in
`Mathlib/Analysis/Calculus/InverseFunctionTheorem/FDeriv.lean`: its source is
`Classical.choose hf.approximates_deriv_on_open_nhds`. The chosen witness is
open, contains its base point, and supports the local inverse theorem.
Neither this contract nor affine equality of chart formulas identifies the
chosen source at two translated centres or supplies a common contained ball.
`G2_2AffineSelectedSourceChoiceObstruction20260924.lean` checks that partial
homeomorphisms can have the same total function and base membership but
different sources.

The Lean countermodels
`shrinkingLocalSource_has_no_uniform_centered_ball` in
`G2_2AffineSheetSelectedSourceUniformityObstruction20260924.lean` and
`shrinkingEnvelope_has_no_uniform_residual_nearLevel` in
`G2_2AffineCanonicalNonescapeOpenEnvelopeObstruction20260924.lean` refute
the quantifier exchange from pointwise open source balls or pointwise
zero-fibre neighbourhoods. They do **not** prove that Mathlib's particular
opaque selected sources shrink, or that the actual canonical physical region
lacks a uniform strip. Consequently they do not disprove the actual
`HasCanonicalNearLevelNonescape` proposition. They show why the current
exported facts cannot discharge it.

## Resolution criterion and check

To make the within-cell counterexample unconditional through the existing
canonical region, prove either a uniform actual reciprocal-grid certificate
or a direct inclusion of some positive affine residual strip in the literal
`canonicalPhysicalRegion`. A theorem transporting the actual chosen
strict-IFT source ball horizontally at fixed grid index is sufficient via
the existing producer chain. No such theorem was found in the present
affine/source-ball and 2026-09-26 modules.

Focused replay from the repository root:

```text
lake env lean Research/NoiseSelectedRectification/G2_2AffineCanonicalCertificateSourceTransport20260924.lean
```

Exit code `0`. Its printed axiom dependencies are only `propext`,
`Classical.choice`, and `Quot.sound`. This audit adds no Lean declaration and
does not change the registry, ledger, or shared task state.
