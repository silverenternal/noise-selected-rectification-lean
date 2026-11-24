# Unit tangent area density on original selected isolated labels

`N2PeriodicSelectedIsolatedAreaFloor20260927.lean` proves that at any **literal original selected index** labelled by an isolated root, the selected zero-normal section area density is exactly `1` for every tangent coordinate. Its canonical base is the actual isolated root and the F-derived tangent kernel has dimension zero, so the relevant tangent derivative has unit norm determinant by the subsingleton theorem. The conclusion applies on the whole actual selected zero section, without shrinking the owner.

This discharges the whole-section positive area-density floor for isolated-labelled original cells and permits `δ=1` in the conditional reverse Gaussian/area comparison. It does not prove that every disjointified isolated owner has an inhabited zero section: its root may have been allocated earlier. Nor does it by itself establish full curved-image tangent landing in that selected section. Focused Lean compilation and printed-axiom inspection passed; aggregate checks are recorded in `05_execution_ledger.md`.

The later `N2PeriodicSelectedIsolatedRootLanding20260927.lean` resolves both inhabitation and full-image tangent landing for **nonempty** isolated-labelled owners; empty duplicate owners remain excluded from that statement.
