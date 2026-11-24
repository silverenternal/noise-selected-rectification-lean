# Affine ball disjointification trace (2026-09-27)

**State:** passed for the ball-provenance trace and conditional fixed-cell
likelihood limit. The canonical source geometry is stronger than the
open-cover fields retained in the certified allocation type.

## Corrected construction audit

`P2NSRSCanonicalGridCOV.reciprocalGridCanonicalOwnedCOVCellSource` is
literally a metric ball centered at its zero-fibre anchor.
`N1CertifiedRadiusAnchoredAllocation20260925` chooses
`commonWindow x = ball x (epsilon x)` and intersects it with that source.
Therefore every parent window `U_i` in the actual construction is a ball
with the same centre and radius equal to the minimum of its two radii.
`N1AffineSourceSphereFinite20260926.finite_horizontal_preimage_sphere`
already proves any such circle has at most two horizontal fibre points.

For an arbitrary sequence of ambient metric balls, the frontier of
`disjointifyCover U n = U n \ ⋃_{k<n} U k` lies in the union of the sphere of
`U n` and the finitely many earlier spheres. Its pullback to the horizontal
zero-fibre parameter is finite, hence Lebesgue- and Gaussian-null. The
global-coordinate inverse maps `(0,t)` to the horizontal parametrization;
outside this finite set, every normal ray has eventually stable membership.
This yields the a.e. trace condition consumed by
`N2AffineCertifiedCellActualLimit20260927`.

The `CertifiedRadiusAnchoredSliceAllocation` structure retains only its
ambient cells, tangent cells, area certificate and coverage, not the parent
ball sequence or radius. Thus a theorem quantified over **every** inhabitant
of that structure cannot use the ball argument. A construction-specific
export must retain or recover a witness `centers, radii` with
`A.anchored.ambientCell n = disjointifyCover (fun k => ball (centers k)
(radii k)) n`. This is the exact remaining predecessor for an unconditional
actual finite-head theorem for the particular constructed allocation.

## Falsification gate

The separate open-cover countermodel uses a non-ball parent window whose
frontier contains a positive one-dimensional interval on the zero fibre.
It disproves the weaker abstract fields but does not contradict the ball
construction. Any claimed automatic trace theorem must either carry the
ball provenance or derive an equivalent finite-frontier property from the
specific construction.

## Verification

`N2AffineBallDisjointificationTrace20260927.lean` proves the same-centre
ball-intersection identity, finite horizontal frontier of every
disjointified ball cell, its a.e. normal indicator trace, and the actual
fixed-cell likelihood limit given a ball-provenance equation. The separate
constructor blueprint records the now-proved existential witness carrying
that equation.

`lake env lean Research/NoiseSelectedRectification/N2AffineBallDisjointificationTrace20260927.lean`
passed. All four `#print axioms` reports contain only `propext`,
`Classical.choice`, and `Quot.sound`.
