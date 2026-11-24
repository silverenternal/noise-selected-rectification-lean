# N1 owned compact tangent-cell atom blueprint

## Purpose

The fixed-level area argument needs one compact Borel tangent domain that is
still contained in an owned product ball.  The existing inverse-slice theorem
provides a positive-radius open ball with stratum ownership and `ContDiffOn`.
This atom shrinks that ball to the closed half-radius ball and transfers those
properties by inclusion.

## Formal target

`exists_owned_compact_tangent_slice_cell` in
`P2N1OwnedCompactTangentCellAtom.lean` proves existence of `ρ > 0` such that
the actual tangent closed ball is compact, Borel, contained in the owned
stratum through `inverseTangentSlice`, and carries inherited `ContDiffOn`.

## Boundary

The theorem is a domain and regularity package only.  It does not prove
injectivity, a metric Jacobian identity, an area formula, Hausdorff density,
normal-Gram cancellation, or the generic nonlinear coarea bridge.
