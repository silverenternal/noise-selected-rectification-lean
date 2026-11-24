# Actual even-sheet canonical radius restriction

`N1PeriodicActualEvenSheetGridRadiusUpper20260927.lean` proves that the literal least-grid canonical COV certificate at every even integer sheet centre cannot have index zero: two distinct points of heights `1/4` and `3/4` lie in its radius-one ball but the actual chart maps them to the same image. Consequently its actual reciprocal-grid source radius is at most `1/2`, and the height-`1/2` point is outside **that centre's own source**.

The proof concerns the actual selected certificate, rather than a shrinkable alternative chart. It yields neither a lower radius bound nor a hole in the entire canonical source union: another centre's source may contain the point. The excluded point has a fixed residual, so it does not witness the arbitrarily small residual escape required to refute canonical nonescape. Focused Lean compilation passed; the three printed theorems use only `propext`, `Classical.choice`, and `Quot.sound`.
