# R4 two-root normalizer lower-bound semantic audit

Date: 2026-09-24

`R4BranchAdaptedTwoRootHLowerBoundAtom20260924.lean` defines `H m n L`
literally as the Lebesgue integral of the existing kernel.  Its reassembly
theorem uses `volume.restrict (W_L union W_R)` and the exact two individual
restricted integrals; the registered `L >= 2` disjointness theorem applies.

`twoRoot_H_lower` uses these same integrands and measures, the two existing
restricted lower bounds, and monotonicity from that union restriction to
`volume`.  It establishes a valid literal-normalizer lower bound.

No declaration uses a nearest-contact weight, a change of variables, an
integral upper bound, or a limit.  Display (13) still needs weighted
halfline integral transport and fixed-profile moment control.
