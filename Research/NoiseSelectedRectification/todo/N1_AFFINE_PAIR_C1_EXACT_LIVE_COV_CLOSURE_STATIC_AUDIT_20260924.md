# N1 affine pair C1 exact-live COV closure — static audit (2026-09-24)

## Scope

Second-stage N1/G2 affine work only. QTDS and the rejected/redirected JMAA
manuscript are not used or counted.

## Literal-object audit

The new module
`N1AffinePairC1ExactLiveCOVClosure20260924.lean` ports the two child-zero
analytic producers to `AffinePairAlignedNormalTubeCell`:

- inverse-agreement/C1 localization;
- compact half-radius containment and derivative-coordinate integrability.

Both constructions inspect only the five COV fields `R`, `covRadius`,
`covShift`, `squareRadius`, and `window`.  The pair-local payload is carried
unchanged.  Each restriction transports the existing
`AffineSameCrossImageAreaCertificate` by the proved `.mono` middleware, so
the external canonical child is still literally `p.2`.

The final flat theorem `exists_affinePair_refinement_exact_live_measureCOV`
returns a refined `AffinePairAlignedNormalTubeCell` with:

- the same retained allocation `R`;
- square radius no larger than the input radius;
- literal cell inclusion into the input tube;
- exact unnormalised live measure pushforward;
- exact normalised live measure pushforward.

No inverse-window, C1, physical-integrability, product-measurability, or
derivative-coordinate-integrability premise is exposed to the caller.
`prior`, `epsilon`, and `0 < epsilon` remain the natural posterior inputs.

## Static status

Root repaired import/namespace and two definitional cell-inclusion
elaborations, then replayed the module with `lake env lean`.  It passes with
only `propext`, `Classical.choice`, and `Quot.sound` and is registered.  No
`sorry` is present.
