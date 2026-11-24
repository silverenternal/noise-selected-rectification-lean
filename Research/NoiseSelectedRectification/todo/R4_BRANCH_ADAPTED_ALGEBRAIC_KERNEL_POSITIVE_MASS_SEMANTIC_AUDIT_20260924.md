# R4 moving algebraic-kernel positive-mass semantic audit

Date: 2026-09-24

`R4BranchAdaptedAlgebraicKernelPositiveMass20260924.lean` imports the literal
kernel and the preceding positive-order integrability producer.  Its three
declarations have the following exact meanings.

| Declaration | Verified statement | Role |
| --- | --- | --- |
| `h_pos_on_Icc_zero_one` | `0 < h m n l y` for `y ∈ Icc 0 1` | explicit compact strict-positivity witness |
| `volume_Icc_zero_one_pos` | `0 < volume (Icc 0 1)` | positive-measure witness |
| `integral_h_pos` | `0 < ∫ y, h m n l y` for `0<m`, `0<n` | finite positive normalizer mass |

The final theorem needs both positivity orders solely because it consumes
`integrable_h`; pointwise exponential positivity itself is order-generic.
The proof applies the real-valued support characterization of a nonnegative,
integrable integral.  It obtains positive support measure by the literal set
inclusion `Icc 0 1 ⊆ Function.support h`, rather than by an unproved claim
about the whole line.

This module does not define a normalized probability measure, identify a
normalizing constant with a manuscript symbol, prove reflection transport,
establish a lower bound uniform in the separation, or assemble display (13)
or (14).  It only discharges the strict-positive half of the finite
normalizer prerequisite for the literal R4 kernel.
