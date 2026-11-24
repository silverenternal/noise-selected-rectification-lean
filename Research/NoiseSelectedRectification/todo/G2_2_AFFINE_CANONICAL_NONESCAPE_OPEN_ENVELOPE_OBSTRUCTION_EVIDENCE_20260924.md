# G2-2 affine canonical nonescape open-envelope evidence (2026-09-24)

## Artifact

`Research/NoiseSelectedRectification/G2_2AffineCanonicalNonescapeOpenEnvelopeObstruction20260924.lean`

## Checked declarations

```text
isOpen_shrinkingAffineOpenEnvelope
affineCounter_zeroFibre_subset_shrinkingEnvelope
shrinkingEnvelope_has_pointwise_zeroFibre_balls
shrinkingEnvelope_has_no_uniform_residual_nearLevel
pointwise_open_zeroFibre_coverage_does_not_force_uniform_nonescape
```

The escaping point at a proposed positive level `l` is literal:
`(2 / l, l / 2)`.  Its residual norm is `l / 2 < l`, while its envelope
defining product is `1 + l / 2`, so it is outside the envelope.

## Focused replay

From the repository root:

```sh
lake env lean Research/NoiseSelectedRectification/G2_2AffineCanonicalNonescapeOpenEnvelopeObstruction20260924.lean
```

Result: passed.  The embedded `#print axioms` audit reports only:

```text
propext
Classical.choice
Quot.sound
```

No `sorry`, project axiom, registry edit, global build, or total-ledger status
change is claimed by this local evidence artifact.
