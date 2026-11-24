# G2-2 refined COV mass-transport blocker audit — 2026-09-21

## Verified available result

`refinedSourceWindow_subcell_has_squareCOV` proves, for a refined Borel cell,

\[
\int_{\operatorname{chart}(C)}g=
\int_C |\det D\operatorname{chart}|\,g\circ\operatorname{chart}.
\]

It supplies source containment, Borel chart image, and a real-valued square
change-of-variables identity.

## Missing statement

The same-cell normal-tube bridge requires the distinct ENNReal transport

\[
\int_C \mathrm{physicalWeight}\,d\mathrm{volume}
=
\int_{\operatorname{coordinateSubcell}(C)}
\mathrm{coordinateWeight},d(\mu\times\nu).
\]

The current API proves neither a source-cell/chart-image equality nor a
measure/density/Jacobian pullback from ambient volume to the arbitrary product
measure.  The coordinate subcell only supplies Borel/section facts.  Thus the
needed `hCOV` premise in `G2_2NormalTubeSameCellChargeBridge20260921.lean` is
not derivable from the available square-COV theorem.

## Disposition

This is a live explicit G2-2 geometric/measure-transport obligation, not a
proof of the generic NSR-S tail bound.  The erroneous inference “square COV
implies same-cell physical mass transport” is retired.  A successor must add
a measure-preserving or absolutely-continuous coordinate equivalence and its
density pullback, then prove the cylindrical-domain, envelope, and
base-charge premises.
