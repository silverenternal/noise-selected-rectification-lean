# R7 critical-root exponentiated multiplicative normalization evidence (2026-09-19)

`R7CriticalRootExpMultiplicative20260919.lean` proves the fixed-scalar limits `T/(2n) * exp(-log(2n)/(2n)) → 1` and `(2n/T) * exp(log(2n)/(2n)) → 1`, using eventual positivity of the critical root. It does not identify a general NSR-S phase or posterior; R7 remains `priority_unverified`.

Verification: `lake env lean Research/NoiseSelectedRectification/R7CriticalRootExpMultiplicative20260919.lean` (no `sorryAx`; standard kernel axioms only).
