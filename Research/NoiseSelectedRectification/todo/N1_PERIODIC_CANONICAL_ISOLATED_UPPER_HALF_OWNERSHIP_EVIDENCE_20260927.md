# Literal upper-half isolated ownership in the canonical selected allocation

`N1PeriodicCanonicalIsolatedUpperHalfOwnership20260927.lean` proves that, under original canonical `HasCanonicalNearLevelNonescape`, every point of the actual residual near-level set with physical height at least `1` has an **isolated** label in the original promoted selected allocation. In particular every literal isolated root `(k,1)` is in the original selected isolated-label union. The proof excludes sheet labels using the actual selected sheet source ball's radius `≤ 1` and its centre on the height-zero sheet.

This is a one-sided ownership result. It does not prove an isolated-label neighborhood below height `1`, a root-scale indicator limit, or a numerical `epsilon²` coefficient for the original selected isolated subunion. Focused Lean compilation passed; both printed theorems use only `propext`, `Classical.choice`, and `Quot.sound`.
