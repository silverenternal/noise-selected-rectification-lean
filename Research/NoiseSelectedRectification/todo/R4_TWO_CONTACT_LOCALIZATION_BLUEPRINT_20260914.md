# R4 two-contact localization blueprint

## Model and scope

The one-dimensional residual is `r(x) = x^2 (x - 1)^4`, with Gaussian
likelihood using the squared misfit `exp(-r(x)^2 / (2 epsilon^2))`.

This atom proves only local, pointwise kernel comparisons on two fixed,
disjoint neighborhoods. It does not use a partition of unity and does not
state a global evidence asymptotic or posterior-selection conclusion.

## Formal route

1. Separate `[-1/3, 1/3]` and `[2/3, 4/3]` as disjoint cutoffs.
2. On the first cutoff, bound `(x - 1)^4` between `16/81` and `256/81`.
   Squaring the residual gives an order-four energy, hence a degree-two
   monomial likelihood kernel and the `epsilon^(1/2)` local scale.
3. On the second cutoff, bound `x^2` between `4/9` and `16/9`.
   Squaring gives an order-eight energy, hence a degree-four kernel and the
   `epsilon^(1/4)` local scale.
4. Package a generic residual-to-kernel sandwich lemma so later work can
   multiply the inequalities by a nonnegative cutoff/prior and integrate.

## Remaining bridge

To compare actual local evidence constants one still needs cutoff-integral
upper and lower estimates (or a DCT after rescaling). To infer global
posterior selection one additionally needs a measurable global partition and
an exterior-tail estimate. Neither is claimed here.
