# G1-2 arbitrary-radius localization obstruction

Status: **kernel-checked obstruction to an arbitrary-radius inference.**
This is not an obstruction to a future geometrically defined radius with its
own derived localization theorem.

The new Lean declaration
P2ArbitraryRadiusLocalizationObstruction.U0_not_subset_constantOne_smallRadius
uses the existing nonempty open source

    U0 = (-2,2) x (-1,1)

and the unrelated radius rho equal to one. The first theorem takes
c=epsilon=zero. The second takes c=one and epsilon=one-half, so the
small-radius set is still empty while (0,0) belongs to U0. Thus the
non-inclusion already holds at strictly positive noise.

Consequently, no theorem whose only allocation input is generic source
membership can derive localization into smallRadiusSet rho c epsilon for an
arbitrary caller-supplied rho, c, and epsilon. The current conditional budget
bridge has exactly such an external localization premise. This result does
not say that the actual NSR-S allocation equals U0, nor that a radius defined
from NSR-S geometry cannot satisfy a separately proved inclusion.

## Reproducibility

The file was registered in the Lake roots and trusted-boundary script. From
the repository root, the following completed successfully:

    lake build Research.NoiseSelectedRectification.P2ArbitraryRadiusLocalizationObstruction
    lake env lean scripts/NSRTrustedBoundary.lean

The build replay completed 8708 jobs. The trusted-boundary replay checked
11209 VPSP declarations. Both new theorems print only propext,
Classical.choice, and Quot.sound.

## Disposition

This retires only the inference from allocation facts to arbitrary-radius
localization. G1-2 and G2-2 remain in progress on a derived physical
redistribution and a geometry-linked section or coarea estimate.
