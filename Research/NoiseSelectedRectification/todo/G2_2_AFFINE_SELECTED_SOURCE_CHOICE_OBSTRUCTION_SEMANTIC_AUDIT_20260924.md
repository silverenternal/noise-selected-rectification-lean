# G2-2 affine selected-source choice obstruction: semantic audit

## Literal object audit

- `strictIFT_source_eq_chosen` audits the actual Mathlib object
  `HasStrictFDerivAt.toOpenPartialHomeomorph`; its source is literally
  `Classical.choose hf.approximates_deriv_on_open_nhds`.
- `identityGlobal` and `identityUnit` have equal total to-functions and both
  contain `0`, while `identity_sources_ne` proves their sources unequal.
  They are genuine `OpenPartialHomeomorph` values, not a propositional toy
  model.
- `rankSelectedOrthogonalProductChart_proof_irrel` shows the exact reach of
  proof irrelevance: it identifies chart terms at one fixed base when only
  the proof of `ContDiff` changes.  A horizontal translation changes the
  `ImplicitFunctionData.pt`, its right coordinate `(z - base)`, and the
  proposition from which the open witness is chosen.  Proof irrelevance does
  not compare those differently indexed choices.

## Conclusion about the old canonical region

The current public strict-IFT API does not determine the source from:

1. the displayed affine to-function;
2. membership of the selected base;
3. local inverse validity; or
4. proof irrelevance.

Therefore this module does **not** prove
`HasAffineSelectedSourceBallTransport` and does **not** prove the old literal
`HasCanonicalNearLevelNonescape`.  Such a proof still needs a theorem about
the actual chosen neighbourhood, or a change in the canonical cell
definition.

## Explicit redesign boundary

`affineExplicitGlobalChart q` is the global translation `z ↦ z - q`; its
source is literally `Set.univ`.  `affineExplicitPhysicalTube 1` is the union
of radius-one balls around the literal affine stratum, and
`hasAffineExplicitNearLevelNonescape` proves unconditional nonescape at level
`1 / sqrt 2` for that tube.

This region is newly defined.  No equality or subset relation with
`canonicalPhysicalRegion` is asserted.  Existing downstream consumers that
mention the old canonical region cannot consume this theorem until a
deliberate interface migration or a literal comparison theorem is supplied.

