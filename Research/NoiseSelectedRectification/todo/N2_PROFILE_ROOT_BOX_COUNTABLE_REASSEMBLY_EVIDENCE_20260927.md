# Profile-class physical root-box reassembly (2026-09-27)

**State: passed for the literal physical profile-class boxes.**

`N2ProfileRootBoxCountableReassembly20260927.lean` proves that every
`PeriodicSimpleRootProfile` admits one positive radius compatible with the
uniform root separation, the uniform local coercivity radius, and the
sheet/isolated height split.  At that radius, the physical boxes indexed by
`profile.roots × ℤ` are measurable and pairwise disjoint.  For every globally
integrable density `f`, the integral over their literal physical union has an
exact countable `HasSum` decomposition into the individual box integrals.

The result is a physical profile-class construction.  It does not identify
these boxes with the original least-grid `Classical.choose` allocation, does
not prove canonical nonescape, and does not provide generic nonlinear
promoted-cell transport.

Verification: focused Lean compilation and axiom printing pass; the common
radius and reassembly declarations use only `propext`, `Classical.choice`, and
`Quot.sound`.

