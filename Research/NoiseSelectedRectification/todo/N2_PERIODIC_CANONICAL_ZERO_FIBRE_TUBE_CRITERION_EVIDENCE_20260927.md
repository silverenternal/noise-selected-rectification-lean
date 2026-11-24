# Uniform zero-fibre tube criterion for canonical nonescape

`N2PeriodicCanonicalZeroFibreTubeCriterion20260927.lean` defines the union of fixed-radius metric balls about the entire literal periodic zero fibre. It proves the tube is open, contains the zero fibre for positive radius, and is invariant under inverse two-shifts. Using the actual periodic residual symmetry and a compact fundamental-core residual gap, it proves that if one uniform positive-radius zero-fibre tube lies inside the **original least-grid canonical source union**, then `HasCanonicalNearLevelNonescape` follows.

The tube-cover premise is a concrete geometric obligation and is not proved here. The theorem does not assert unconditional canonical nonescape. Focused Lean compilation and printed-axiom inspection passed; aggregate checks are recorded in `05_execution_ledger.md`.
