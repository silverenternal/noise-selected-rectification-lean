# N3 fixed-cell indicator stability — 2026-09-26

Status: **proved atom; exact fixed-cell limit remains blocked**.

`N3FixedCellIndicatorStability20260926.lean` proves that along each fixed
normal rescaling ray, membership in the **literal selected-cell curved image**
eventually agrees with membership of the zero-normal point whenever that point
is outside the image frontier. This applies to interior and exterior points.
The same file proves a half-space boundary counterexample: the zero trace is
empty at a boundary point, while every positive-noise point on a positive
normal ray belongs to the cell. Consequently the proved zero-section area
formula cannot alone supply the fixed-cell limit coefficient.

The shortest rigorous DCT bridge is: prove the selected image's zero-normal
frontier has tangent-volume zero (or establish the appropriate one-sided
boundary coefficient), then combine the pointwise indicator stability with
the existing exact inverse COV, continuous live multiplier on local compact
charts, and an integrable normal Gaussian × bounded tangent majorant. For a
general nonlinear zero fibre, null frontier trace is **not** inherited merely
from the fact that source cells are ambient balls: a positive-area fibre
piece can lie on another source sphere. An affine calibration should prove its
own null-trace geometry before using this bridge.

Focused verification from the repository root:

```text
lake env lean Research/NoiseSelectedRectification/N3FixedCellIndicatorStability20260926.lean
exit 0
axioms: propext, Classical.choice, Quot.sound
```

No global fixed-cell limit or posterior conclusion is claimed.
