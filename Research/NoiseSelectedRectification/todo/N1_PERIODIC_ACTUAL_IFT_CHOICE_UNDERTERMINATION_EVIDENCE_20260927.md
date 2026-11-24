# Actual periodic strict-IFT witness specification does not force uniform neighborhoods

`N1PeriodicActualIFTChoiceUndertermination20260927.lean` uses the **actual periodic selected implicit data, product map, and derivative equivalence**. At root `n` it intersects the existing chosen strict-IFT source with the ball of radius `1/(n+1)`. It proves each shrunk source still contains that root, is open, and satisfies the same `ApproximatesLinearOn` strict-IFT certificate, while the family has no common positive-radius root-centered ball.

This is a formal underdetermination result for the IFT witness specification: pointwise admissibility alone cannot imply the uniform radius needed by original canonical nonescape. It is **not** a counterexample to the currently fixed `Classical.choose` source family and does not prove `¬hnonescape` for that family. Focused Lean compilation and printed-axiom inspection passed; aggregate checks are recorded in `05_execution_ledger.md`.
