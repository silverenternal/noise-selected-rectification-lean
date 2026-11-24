# N1 energy-safe relative normal multiplier evidence (2026-09-25)

Scope is active second-stage N1/G2 only. QTDS, the former JMAA submission, R4
and R7 count zero.

`N1EnergySafeRelativeNormalMultiplier20260925.lean` caps the derivative-safe
radius at `1` and `(‖x‖+1)⁻¹`. It proves that energy-safe geometry implies the
existing strengthened geometry on the identical chart; the actual relative
multiplier has the same determinant/Cramer factor but the centre-independent
Gaussian factor `exp 2`; and such a rectangle exists while preserving target
membership, inverse-chart germ agreement, C¹ regularity, integrability and
the existing weighted limit.

The exponentially growing centre-energy factor is therefore removed from the
live route. The remaining derivative/Cramer powers require rankwise control
or absorption into the existing polynomial `G_q` penalty.

Focused verification passes. The three printed theorems depend only on
`propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx`.
