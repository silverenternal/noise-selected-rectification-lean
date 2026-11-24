# R2 moving local normal-slab prior mass: blueprint

Status: `in_progress` (bridge proved; chart-specific lower bound open).

For a literal local inverse normal slab `S_epsilon`, the required R2 chain is:

1. prove `S_epsilon` lies in the F-derived inverse chart and in
   `{z | ||residual z|| <= L * epsilon}`;
2. prove its actual Gaussian likelihood integral is at least
   `c * epsilon^normalRank`;
3. use `residualGaussianLikelihood <= 1` to obtain the same lower bound for
   `mu.real S_epsilon`;
4. apply the R2 local-rectangle sublevel inclusion.

`R2LocalSlabPriorMass.lean` proves steps 3--4 without axioms.  The currently
open atom is step 2 for the *moving* slab.  Existing
`exists_rawRectangle_integral_lower` proves a lower bound on a fixed
normal-times-tangent rectangle, but its proof integrates the Gaussian over
the full fixed normal ball.  It therefore cannot be reinterpreted as a
lower bound on `||normal|| <= epsilon`.

The needed next Lean result is a local inverse-COV theorem whose coordinate
domain is `closedBall normal0 epsilon x closedBall tangent0 r`, together with
a positive lower bound for the live density/Jacobian on one fixed compact
chart cell.  Its physical image must be retained literally so it can be fed
to `exists_inverseNormalSlab_subset_residualSublevel`.
