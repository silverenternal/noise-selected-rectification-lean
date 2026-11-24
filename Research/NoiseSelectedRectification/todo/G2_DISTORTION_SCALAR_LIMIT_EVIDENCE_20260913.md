# G2 scalar distortion factor limit evidence

`P2ENNRealDistortionScalarLimit.lean` proves
`tendsto_upper_distortion_factor`: the product of the `toNNReal` power factor
and the finite-point `ofReal` inverse factor tends to `1` as `δ → 0`.

The focused command `lake env lean Research/NoiseSelectedRectification/P2ENNRealDistortionScalarLimit.lean`
passes with only `propext`, `Classical.choice`, and `Quot.sound` in the axiom
audit. This is scalar supporting evidence; geometric application remains open.
