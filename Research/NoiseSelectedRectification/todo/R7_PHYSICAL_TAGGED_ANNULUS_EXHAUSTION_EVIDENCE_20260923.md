# R7 physical tagged-annulus exhaustion evidence (2026-09-23)

## Scope

This evidence records the finite-annulus bridge between the physical raw R7
normal-window law, its already-verified normal-skew COV, and the finite
three-piece tagged-square construction.  It is deliberately an unnormalised
mass statement.  It does **not** establish an unbounded tagged coordinate-law,
a normalized posterior limit, total variation convergence, or a publication
claim.

## Implemented atom

`R7PhysicalTaggedAnnulusExhaustion20260923.lean` proves, for each Borel normal
window `J` and natural `n`, that the normal-skew image of the exact physical
source three-piece preimage, with square bounds
`[1/(n+1), n+1]`, is exactly the literal target joint-density restriction to
the strictly positive target square annulus.

```lean
map_r7RawThreePieceNat_eq_targetAnnulus
```

The proof first identifies the finite physical source image with the target
three-piece restriction using the earlier raw COV.  It then proves that this
three-piece set is the positive annulus union the zero first-coordinate fibre,
and removes only that fibre using the pre-existing product-density nullity
certificate.

At the same finite annulus, the stronger tagged identity

```lean
map_squareSignJointMap_map_r7RawThreePieceNat_eq_twoTaggedBranches
```

identifies the tagged square image with the sum of its positive and negative
tagged target-coordinate branches.  This is still a finite annulus equality;
it does not take a limit of the tagged measures.

The companion theorem

```lean
tendsto_r7RawThreePieceNat_mass
```

transports the certified target-annulus mass exhaustion back to these exact
physical source restrictions.  Its limit is the mass of the physical raw law
restricted to `r7SourceNormalWindow`; it is not a statement about the
pushforward under the later square/sign coordinate.

## Focused verification

Executed from repository root:

```text
lake env lean Research/NoiseSelectedRectification/R7PhysicalTaggedAnnulusExhaustion20260923.lean
```

Result: success.  The emitted `#print axioms` reports only Lean's standard
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.

## Dependencies

- `R7PhysicalRawThreePieceReassembly20260923.lean`
- `R7TargetSquareAnnulusExhaustion20260923.lean`

## Next boundary

A separate theorem would be needed to control the *tagged* pushforwards along
this exhaustion as measures (and then any normalization or stronger topology).
This atom provides the finite physical source/target identification and raw
mass limit needed before attempting that step.
