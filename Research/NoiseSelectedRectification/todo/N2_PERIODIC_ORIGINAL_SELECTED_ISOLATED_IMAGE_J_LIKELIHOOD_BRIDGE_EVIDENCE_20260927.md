# Original selected isolated image J and likelihood charge

`N2PeriodicOriginalSelectedIsolatedImageJLikelihoodBridge20260927.lean` compares two charges on each **same original allocated isolated-labelled physical cell**, under the existing explicit `HasCanonicalNearLevelNonescape` and nonempty-zero-fibre premises. The unweighted actual-chart image charge `J_i` is exactly the live intrinsic root `G_q` value times the standard Gaussian prior mass of that cell, by the earlier actual inverse COV theorem. The root-weighted physical source charge `W_i(epsilon)` uses the same root value times the true residual-likelihood integral on that cell.

The new Lean theorems prove:

- `imageJ_eq_weighted_at_zero`: `J_i = W_i(0)`, because the residual likelihood is identically one at zero noise.
- `weighted_le_imageJ`: `W_i(epsilon) <= J_i` for positive `epsilon`, using the pointwise likelihood bound by one and the probability prior's finite cell mass.
- `imageJ_le_mul_weighted_of_cell_mass_le`: `J_i <= K * W_i(epsilon)` if the **same cell** satisfies the explicit reverse mass premise `prior(cell_i) <= K * likelihoodMass_epsilon(cell_i)`.

The proved quadratic bound on the sum of the `W_i(epsilon)` has the wrong inequality direction for bounding the epsilon-independent `J_i`. In particular, a constant `K` in the reverse mass premise cannot be inferred from the existing likelihood upper bound. The theorem makes the additional lower likelihood-mass requirement explicit; it does not assert one for the original cells or promote generic N2. The exact same-cell COV and finite uniform sum for `J_i` remain valid, but finite is not `O(epsilon^2)`.

Focused verification: `lake env lean Research/NoiseSelectedRectification/N2PeriodicOriginalSelectedIsolatedImageJLikelihoodBridge20260927.lean` passed. The three printed axiom lists contain only `propext`, `Classical.choice`, and `Quot.sound`.
