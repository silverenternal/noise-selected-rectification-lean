# N1 affine all-child live measure-COV: static draft evidence

## Scope

This row belongs only to the second-stage N1/G2 programme.  It does not use
or count QTDS or the preceding JMAA submission.

Lean draft:

`Research/NoiseSelectedRectification/N1AffineAllChildLiveMeasureCOV20260924.lean`

## Literal dependency audit

The old `AffineAlignedFirstNormalTubeCell` contains five COV-relevant fields:

- `R`;
- `covRadius`;
- `covShift`;
- `squareRadius`;
- `window`.

Its remaining `areaCertificate` is the only stored field whose type names
canonical child zero.  The following downstream objects do not inspect that
certificate or its child index:

- physical square and its measurability/source containment;
- selected product space and physical-to-selected map;
- physical Gaussian-likelihood density;
- selected local inverse density and frozen-Haar pullback;
- exact selected product cell;
- variable physical correction;
- corrected explicit and live selected numerator measures;
- subsetwise measure COV and normalized pushforward.

The child index is essential again only when an area certificate is consumed
by a same-child `sliceCharge` bound.  It must not be erased at that boundary.

## Implemented typed separation

The draft introduces `AffineAlignedNormalTubeCOVData`, containing exactly the
five child-independent fields.  Both the old child-zero cell and the new
`AffinePairAlignedNormalTubeCell ... p q` have literal forgetful maps into
this view.  The pair projection discards only pair localization and the
external-child area certificate; it changes no allocation, centre, square,
coordinate, density or measure.

Nine `first_toCOVData_*` audit lemmas state definitional equality with the
registered child-zero cell, coordinate, physical density, live inverse
density, product cell, product density, correction, corrected measure and
live measure.  These are intended to make replay catch any accidental object
replacement in the refactor.

On this view the draft defines the corrected/live cell measures and proves
the exact consumer chain

```text
subsetwise integral COV
  -> measurable-subset measure COV
  -> exact map equality
  -> exact normalized map equality.
```

`AffinePairAlignedNormalTubeCell.exact_live_measureCOV` specializes the chain
to an arbitrary external child `p.2`.

## Status and exact remaining obligation

Status: **focused_replay_passed**.

Root repaired the extension-name resolution and decomposed the expensive
measure rewrite into explicit measure-evaluation steps.  `lake env lean`
passes with only `propext`, `Classical.choice`, and `Quot.sound`; the module
is registered.  Full serialized project replay remains pending for this
batch.

Even after replay, the theorem is a consumer.  The remaining producer is the
analytic statement `HasAffineAllChildIntegralSubsetCOV
(affinePairAlignedNormalTubeCellToCOVData P) prior epsilon` on each literal
pair cell.  Existing child-zero analysis shows its
proof uses the five COV fields rather than `areaCertificate`; the next minimal
step is to parameterize the existing subset-integrability/inverse-COV proof
over `AffineAlignedNormalTubeCOVData`.  No theorem in this draft claims that
producer already exists.

## Semantic guardrail

The COV view deliberately forgets the external child only for selected-map
COV.  Charge estimates must continue to use
`P.areaCertificate`, whose conclusion names the literal child `p.2`.  Thus
this refactor cannot silently replace an all-child charge by child zero.
