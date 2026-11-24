# Finite centre-only factor for the same-cell local Gq bound

`N1N2EnergySafeFiniteFactor20260927.lean` constructs an explicit finite `energySafeFiniteNoiseCentreBound` from the actual centre derivative norm, positive glued Cramer scale, ambient/normal dimensions, and Gaussian prior normalizing constant. On any energy-safe strengthened inverse rectangle, N1's integrated finite-noise factor at every tangent coordinate in its closed tangent ball is bounded by this **centre-only** constant. The bound does not depend on the noise level.

Combining this estimate with the derived owned normal-Gram floor from `N1N2CommonEnergySafeLocalGq20260927`, the file proves that one positive common radius and one `c > 0` work for **every epsilon > 0** in the same-cell local normal-rectangle inequality: the rescaled finite-noise mass is at most `centreBound * ENNReal.ofReal c⁻¹ * ENNReal.ofReal D` times the original promoted cell's intrinsic `G_q` slice charge. The theorem still displays pivot/dimension compatibility, canonical `hnonescape`, Gaussian prior compatibility, and a same-cell physical Gram upper bound `D`. It does not identify the entire actual promoted finite-noise physical cell with the local rectangle or make the centre constants summable across all cells.

Focused Lean compilation passed; both printed theorems use only `propext`, `Classical.choice`, and `Quot.sound`.
