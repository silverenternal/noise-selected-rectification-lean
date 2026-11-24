# P2 arbitrary-radius localization obstruction (2026-09-18)

`P2ArbitraryRadiusLocalizationObstruction.lean` independently kernel-checks
that the model set `U₀` is not contained in the constant-one region for small
localization radii (including the half-radius specialization). The printed
declarations use only ordinary Lean logical axioms and no `sorryAx`.

This is a negative atom: it rules out a tempting uniform constant-one
localization shortcut, but does not itself prove the desired NSR-S allocation
or any parent gate. It is registered as obstruction evidence; G1-2 remains
`in_progress`.
