# Product rectangle lintegral evidence

`P2ProductRectangleLintegral.lean` proves exact rectangle factorization
`lintegral_prod_rectangle_mul` for arbitrary SFinite measures μ,ν and
AEMeasurable nonnegative factors. It rewrites the rectangle restriction via
`Measure.prod_restrict` and applies `lintegral_prod_mul`; no geometric map or
area/COV claim is assumed.

Check: `lake env lean Research/NoiseSelectedRectification/P2ProductRectangleLintegral.lean`
exit 0 (warnings only); axioms exactly propext, Classical.choice, Quot.sound.
SHA-256: `0ee1a6ab0a2b8305a161b116e467b63f4a04a59f23818213291400eea95e9a5a`.
