# R2 moving normal-slab COV and density-floor atom

Status: `in_progress`.

For a literal clean-stratum point `x`, choose one F-derived Euclidean inverse
cell on which the following inputs are already certified:

1. the inverse agrees with the IFT inverse and is `C1`;
2. its actual COV determinant times the compatible Gaussian-prior density has
   a positive floor;
3. the residual is bounded above by a fixed multiple of the normal coordinate.

The new atom must retain the **moving** coordinate set

`closedBall p0.fst epsilon × closedBall p0.snd s`

and its literal physical image under the inverse.  COV and the density floor,
combined with the product Gaussian-ball estimate, should yield an
`epsilon ^ normalRank x` lower bound for that image's actual likelihood.

This is stronger in set identity than the existing fixed-cell evidence floor:
the latter integrates over a fixed normal radius and cannot by itself be sent
through the R2 residual-sublevel inclusion.  The result remains local and
does not assert uniform chart radii, a global cover, or a coarea formula.
