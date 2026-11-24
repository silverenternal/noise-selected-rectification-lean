# N3 fixed-cell normalized remainder bridge (2026-09-25)

`P2N3FixedCellNormalizedRemainderBridge20260925.lean` proves
`tendsto_setIntegral_ratio_of_remainder`.  Let `S` be a full physical
rectangle, `A` a selected allocation subcell, and `R` the literal remainder.
The theorem requires explicit numerator and denominator decompositions

```text
∫_S = ∫_A + ∫_R
```

for every noise value.  If the full numerator and denominator divided by a
common scale tend to `L` and a nonzero `D`, while both remainder terms divided
by that scale tend to zero, then the normalized ratio on `A` tends to `L / D`.
The scale is required to be eventually nonzero so the rescaled quotient is
identified with the original ratio.

This is a genuine N3 fixed-cell bridge: it combines the existing normalized
subcell subtraction theorem with the quotient limit and handles numerator and
denominator together.  It does not assert a physical allocation/remainder
decomposition, a cell limit, or a common `G_q` majorant; those remain explicit
caller obligations.

Focused verification from repository root:

```text
lake env lean Research/NoiseSelectedRectification/P2N3FixedCellNormalizedRemainderBridge20260925.lean
```

The check exits 0.  The printed theorem dependencies are only
`propext`, `Classical.choice`, and `Quot.sound`.
