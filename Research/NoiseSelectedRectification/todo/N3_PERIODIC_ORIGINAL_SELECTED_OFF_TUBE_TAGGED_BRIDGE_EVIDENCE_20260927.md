# Original selected region versus the tagged chart image

`N3PeriodicOriginalSelectedOffTubeTaggedBridge20260927.lean` isolates the exact part of the original selected sheet-label region omitted by the tagged sheet-image branch: sheet-labelled points outside the literal `periodicSheetTube`. Under the displayed original canonical `hnonescape` and nonempty-fibre assumptions, it proves a set-level partition and the exact finite-noise likelihood identity

`original selected-region likelihood = taggedJointImageEvidence + originalSelectedSheetOffTubeLikelihood`.

It identifies the N3 tagged evidence with the Gaussian normalizer times the separately established N2 tagged physical-image mass. The off-tube likelihood is `o(epsilon)` by the existing global sheet-tube complement bound, and its true full-posterior mass tends to zero. Hence tagged-image evidence divided by `epsilon` tends to the **full Gaussian-prior leading coefficient**. This is a leading-order bridge, not an exact equality between the tagged image and all sheet-labelled selected cells, and it does not remove canonical `hnonescape`.

Focused Lean compilation passed; five printed theorems use only `propext`, `Classical.choice`, and `Quot.sound`.
