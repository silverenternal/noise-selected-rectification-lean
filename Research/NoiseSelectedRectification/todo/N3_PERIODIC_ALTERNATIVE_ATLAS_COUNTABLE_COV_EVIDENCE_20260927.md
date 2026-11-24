# Countable branch COV for the equivariant alternative periodic atlas

`N3PeriodicAlternativeAtlasCountableCOV20260927.lean` proves the alternative common-radius root balls are pairwise disjoint and disjoint from the explicit sheet source. It gives exact sheet-plus-countable-root decomposition for any integrable source function on their union. Under an explicit `IntegrableOn` hypothesis on the full root union and the registered per-root physical COV certificate, it reassembles the actual `periodicMixedForward` root-branch output-test integrals as a `tsum`. The sheet branch uses the actual valid residual-normal/tangent chart and its Jacobian. The module also proves the full periodic mixed forward map is not injective on the sheet strip, so a single square forward COV there would be false.

A packaged theorem chooses the **same** positive radius and residual level for alternative-atlas low-residual nonescape and the countable root-branch COV, with the root-union `IntegrableOn` premise displayed for each output test.

This remains an alternative atlas, not the original fixed canonical selected allocation. It does not yet by itself identify the Gaussian-prior posterior law or remove the explicit root-union integrability premise. Focused Lean compilation and printed-axiom inspection passed; aggregate checks are recorded in `05_execution_ledger.md`.
