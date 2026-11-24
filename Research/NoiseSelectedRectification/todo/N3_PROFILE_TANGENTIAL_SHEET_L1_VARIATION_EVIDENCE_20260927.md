# N3 profile sheet: physical L1 first variation

`N3ProfileTangentialSheetL1Variation20260927.lean` strengthens the existing
moving-sheet first-difference-quotient theorem. For every
`PeriodicSimpleRootProfile`, the actual rescaled sheet kernel quotient
(including its moving window) converges in **Lebesgue L1** on the full
`(s,u)` plane to the odd sheet variation kernel:

`∫ ‖profileSheetDifferenceQuotient profile ε p − sheetVariation profile p‖ dp → 0`
as `ε ↓ 0`.

The same module also proves the named Lean theorem
`profileSheetDifferenceQuotient_tangential_uniform`: for every `η > 0`,
one sufficiently small-noise range works **simultaneously for every**
continuous tangential test `φ` with `∀ s, ‖φ s‖ ≤ 1`, and the absolute
sheet difference-quotient integral against `φ` is less than `η`.

The proof derives a common integrable `2*sheetQuotientMajorant` bound from
the existing genuine profile-sheet inequality and the odd-limit bound,
then applies dominated convergence to the absolute error. It retains the
noncompact tangential axis and the literal moving window. The second theorem
uses `|∫φ h|≤∫|h|` and the odd variation kernel's zero tangential integral
to prove uniform control over all unit-bounded continuous tangential test
factors on the **sheet contribution**. It does
not yet prove the full posterior's uniform first-order BL correction: root
boxes, cemetery, and normalization must be combined with this L1 estimate.

Focused verification:
`lake env lean Research/NoiseSelectedRectification/N3ProfileTangentialSheetL1Variation20260927.lean`
passed for both named theorems; `#print axioms` lists only `propext`, `Classical.choice`, and
`Quot.sound`. No `sorry` or custom axiom is present.
