# Finite ENNReal distortion limit evidence

`P2ENNRealFiniteLimitDiscovery.lean` closes two minimal limits at δ→0:
`ofReal (1-δ)⁻¹ → 1` and `ofReal (1+δ) → 1`. It uses
`MeasureTheory`'s finite-point `tendsto_inv_iff`, avoiding the false global
`ContinuousInv₀ ℝ≥0∞` route. Final check: `lake env lean ...` exit 0,
warnings only; axiom audit line gives propext/Classical.choice/Quot.sound.
SHA-256: `5ed3bab7a7d7adb9f00096f1461124bc0ff672de561585bb9be6254de56aba5c`.
The remaining rpow/toNNReal factor limits still require composition with the
known continuous coercions.
