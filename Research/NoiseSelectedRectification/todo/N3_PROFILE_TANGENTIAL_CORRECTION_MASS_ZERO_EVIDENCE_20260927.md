# N3 signed first-correction conservation law

`N3ProfileTangentialCorrectionMassZero20260927.lean` proves for every
`PeriodicSimpleRootProfile` that the genuine signed tangential first
correction integrates the constant-one test to zero and has exactly zero
mass on the whole real line. This formalizes the normalization cancellation
between the atomic root gain and the sheet loss used in the English paper.

The proof uses the already checked countable atomic integral formula and
the sheet probability density's integral-one theorem. It separately proves
finite variation of this signed measure so that Mathlib's constant-integral
equals whole-space mass theorem applies. It adds no new profile assumptions
and does not imply a total-variation first-order limit; the latter is
refuted by `N3ProfileTangentialVariationLower20260927.lean`.

Validation: `lake env lean Research/NoiseSelectedRectification/N3ProfileTangentialCorrectionMassZero20260927.lean`
passed. The printed axiom lists contain only `propext`, `Classical.choice`,
and `Quot.sound`. A complete registered build and trusted-boundary replay
are recorded in the execution ledger after integration.
