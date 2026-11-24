# G2-1 fixed-source window Borel pullback — failed Lean attempt

Date: 2026-09-15

Status: **failed implementation attempt; no theorem retained.**

The attempted module P2NSRSFixedSourceWindowBorelPullback.lean tried to pull a Borel physical
set back through the derived common COV window and prove its zero-normal
actual-slice image equality. It failed compilation and its printed
declarations reached sorryAx; the file was removed and was never registered.

The immediate Lean failure is that the available Set.piecewise extension of
the chart inverse does not simplify to actualZeroSlice at the desired
coordinate without a stronger common-domain coercion/equality interface.
The existing common-window theorem supplies equality only after membership in
the Euclidean window. It does not provide a reusable theorem identifying the
piecewise extended chart inverse with the actual slice in the preimage
calculation.

The next admissible work is a small local API lemma which rewrites that
piecewise extension on the derived window, with the membership witness kept
explicit. No arbitrary-source containment, global image equality, or G2-1
promotion follows from this failure record.
