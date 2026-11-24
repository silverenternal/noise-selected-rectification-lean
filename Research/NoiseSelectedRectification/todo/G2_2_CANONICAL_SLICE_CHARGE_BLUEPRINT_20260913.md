# Canonical allocated slice charges from the literal intrinsic budget

Construct a countably additive measure by summing the existing Hausdorff
stratum measures with the actual closed-grid intrinsic `G_q` density. For each
existing canonical physical allocation index, define its charge as this
measure of its literal allocated zero slice.

Use the already-derived measurability and disjointness of these slices to
prove that their total charge is at most the global intrinsic mass. Derive
summability of the real/nonnegative-real charges from the one finite global
`HasClosedGridIntrinsicGqBudget`; no owner multiplicity, free child weights,
or separate child summability is allowed. Show the charge is explicitly a
sum of restricted Hausdorff density integrals.

This closes the measure allocation step, not the physical likelihood bound:
an ambient allocated cell may have a zero/empty base slice. A uniform normal
transport estimate charging ambient cell mass to this exact zero slice is
still a separate obligation and is not postulated as an accomplished result.

Acceptance: focused Lean build and explicit `#print axioms` for all new
theorems, only `propext`, `Classical.choice`, `Quot.sound`. No parent gate is
promoted on this measure construction alone.
