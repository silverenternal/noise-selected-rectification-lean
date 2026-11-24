# Affine selected-source finite-head radius evidence (2026-09-24)

`G2_2AffineSelectedSourceFiniteHeadRadius20260924.lean` proves
`exists_affineSheet_selectedSource_common_ball_finset`: every explicitly
finite collection of literal affine-sheet centres has a common positive radius
whose ball at each centre is contained in that centre's actual selected
strict-IFT source.  The proof takes a finite infimum of the established
pointwise radii, with a separate empty-head branch.

The sources are not identified with each other.  This is not a statement over
the noncompact full sheet and yields no global source transport, uniform grid,
nonescape, coarea, tail, or posterior result.
