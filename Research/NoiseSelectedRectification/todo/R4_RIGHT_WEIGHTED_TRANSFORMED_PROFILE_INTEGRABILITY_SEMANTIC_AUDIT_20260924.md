# R4 right weighted transformed-profile integrability semantic audit

Date: 2026-09-24

`R4BranchAdaptedRightWeightedTransformedProfileIntegrabilityAtom20260924.lean`
has one public theorem.

| Declaration | Verified scope |
| --- | --- |
| `integrableOn_rightWeightedTransformedProfile_Ioi` | For unrestricted `m : Nat`, `hn : 0 < n`, and `hα : 0 ≤ α`, the profile `|v|^α * exp(-v^(2n)/(2*2^(2m)))` is integrable under `volume.restrict (Ioi 0)`. |

The proof uses Mathlib's positive-ray exponential-`rpow` integrability
theorem.  The absence of an `m > 0` premise is intentional: `m` is only in
the positive constant `2^(2m)` and does not determine tail decay.

The declaration provides no claim under another measure, on the full line,
or about COV, moments, normalizers, or display (13).
