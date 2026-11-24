# R4 left weighted transformed-profile integrability semantic audit

Date: 2026-09-24

`R4BranchAdaptedLeftWeightedTransformedProfileIntegrabilityAtom20260924.lean`
has one public declaration.

| Declaration | Verified scope |
| --- | --- |
| `integrableOn_leftWeightedTransformedProfile_Ioi` | For `hm : 0 < m` and `hα : 0 ≤ α`, the literal fixed profile `|u|^α * exp(-u^(2m)/(2*2^(2n)))` is integrable under `volume.restrict (Ioi 0)`. |

The proof uses the positive-ray identity for the absolute value and the
Mathlib exponential-`rpow` integrability theorem.  Its assumptions are
exactly `hm` and `hα`; `n : Nat` is unrestricted.

This declaration ends at the stated restricted measure and does not provide
an assertion on another domain or under another measure.
