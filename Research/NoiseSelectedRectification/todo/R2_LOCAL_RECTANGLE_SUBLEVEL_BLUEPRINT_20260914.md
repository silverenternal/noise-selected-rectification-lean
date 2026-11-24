# R2 local rectangle to actual sublevel blueprint

For a clean stratum point `x`, the F-derived rank-selected local inverse has
coordinates `(normal, tangent)`.  Existing clean local geometry supplies a
radius `r > 0` and a constant `L >= 0` such that the actual residual norm is
at most `L` times the normal-coordinate displacement throughout the closed
inverse-chart ball.

At every positive noise `epsilon`, intersecting that fixed local ball with
the normal ball of radius `epsilon` therefore lies in the literal residual
sublevel `{z | ||residual z|| <= L epsilon}`.  This is the needed geometric
half of a lower sublevel power law.

The remaining analytic half is separate: establish a lower bound of order
`epsilon^q` for the ambient prior mass of this moving local slab.  The
generic measure lemma in the same module transfers that bound through the
set inclusion.  Only after this mass estimate is available may
`R2SublevelEvidenceLowerPower` be applied to obtain an evidence lower bound.

This atom does not assert a local mass estimate, global sublevel power law,
canonical-cell comparison, posterior convergence, or NSR-S selection.
