# G2-2 owner-map interface evidence (2026-09-13)

Focused source inspection confirms that
`P2NSRSNearLevelFrozenGramInterface.nearLevelCanonicalAllocationLabel` has
type `ℕ → ι` and is definitionally tied to each existing allocation center.
The allocation-cell measurability, disjointness, and finite head/tail identities
are already checked in the cited files.

No checked declaration supplies the required estimate
`cellIntegral n ≤ K * ε^q * intrinsicMass (owner n)` or a bounded multiplicity
map.  Therefore this evidence closes the indexing/type portion only; it does
not advance the G2-2 gate.  Status remains `in_progress`.
