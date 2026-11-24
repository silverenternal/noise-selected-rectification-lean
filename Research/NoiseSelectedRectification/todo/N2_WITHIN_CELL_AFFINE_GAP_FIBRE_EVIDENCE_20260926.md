# N2 within-cell affine gap and inverse-coordinate evidence (2026-09-26)

## Lean artifact

`Research/NoiseSelectedRectification/N2WithinCellAffineGap20260926.lean`
uses the actual `nearLevelCanonicalAllocatedCell` (Lindelöf selection followed by
disjointification), its exported canonical stratum base and ambientization,
and the actual `localCOVCellChart`.

The affine F-side skeleton has a linear forward map with zero at every selected
stratum base. The canonical ambientized square coordinate therefore satisfies
`localCOVCellChart z = z - base`. Every selected source cell lies in a
reciprocal-grid ball of radius at most one around that base, so every selected
chart image lies in the unit ball around coordinate zero. The exact affine
zero fibre is unbounded and is covered by the promoted allocation. Hence
`affine_exists_zeroFibre_in_withinCell_gap` proves that **some actual cell**
contains a zero-fibre point absent from its own selected chart image:

`∃ n z, z ∈ cell n ∧ z ∉ selectedCellChartImage n ∧ residual z = 0`.

This is specifically `cell n \ (chart n '' cell n)`, not
`univ \ (chart n '' cell n)`. The terminal theorems show failure of universal
self-coverage and of every uniform positive residual-norm or squared-energy
lower bound on these literal within-cell omissions.

## Coordinate direction

The selected chart image consists of **coordinate values**. Comparing it to
the physical cell as subsets of the same Euclidean type is well typed but does
not express physical coverage. `selectedCellPhysicalInverse_image_eq_cell`
proves for every actual selected cell, with the same exported base and
canonical ambientization, that

`selectedCellPhysicalInverse n '' (selectedCellChartImage n) = cell n`.

The proof uses the reciprocal-grid certificate to put the entire disjointified
cell inside the source of the rank-selected strict-IFT partial homeomorphism.
The inverse here is that partial homeomorphism's topological inverse composed
with the inverse canonical ambientization. This exact identity alone does not
establish agreement of the separately defined Euclidean local inverse used by
the Gaussian COV path on every promoted cell: the currently available inverse
agreement is local at a germ, and the canonical source inclusion has not been
shown to lie in that agreement domain.

## F-side scope

The affine map, clean-stratum compatibility, local ownership, and unbounded
zero fibre are concrete. `affineSheet_zeroFibre_nonempty` is also already
proved in `G1_2AffineSheetAnchoredAllocation20260923.lean`, so `hne` can be
instantiated. The exact promoted allocation additionally takes
`hnonescape : HasCanonicalNearLevelNonescape ...`; this file keeps that
premise explicit. Existing affine bridge theorems derive it from a uniform
reciprocal-grid certificate or source-ball transport, but the scan found no
unconditional affine nonescape theorem. Thus the within-cell counterexample
is a theorem about every *existing* affine promoted allocation, conditional
on its geometric nonescape witness; it is not an unconditional constructed
instance of that witness.

## Focused verification

`lake env lean Research/NoiseSelectedRectification/N2WithinCellAffineGap20260926.lean`
passes. `#print axioms` for the inverse-image identity, within-cell zero-fibre
witness, self-coverage failure, and squared-energy gap failure reports only
`propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.
