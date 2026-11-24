# N2 canonical subcell volume/COV type audit (2026-09-26)

The existing theorem
`N2NearLevelCanonicalSubcellCOVAssembly20260926.integralOn_nearLevelCanonicalAllocatedCell_chart_image_eq_integralOn_actualDerivative`
provides an exact chart-image change of variables for real-valued Bochner
integrands.  A tempting constant-one specialization does not directly produce
an `ENNReal` volume identity: `volume image` is an `ENNReal` measure value,
whereas the theorem's `integral` is a real-valued Bochner integral.  The local
API currently has no registered `ENNReal` COV counterpart or `toReal` bridge
with the required finiteness hypotheses.  The draft specialization was
therefore removed and no unverified theorem was registered.

The existing real-valued determinant integral theorem remains the strongest
verified ambient COV middleware.  Upgrading it to Hausdorff/zero-fibre transport
requires a separately typed ENNReal area/coarea interface.
