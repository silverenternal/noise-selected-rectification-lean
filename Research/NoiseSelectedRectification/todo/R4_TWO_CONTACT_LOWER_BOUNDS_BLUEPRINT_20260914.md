# R4 two-contact matching lower bounds blueprint

The fixed cutoffs are used only as containers for shrinking closed intervals.
Near zero use `[-sqrt(epsilon), sqrt(epsilon)]`; for `epsilon <= 1/9` it lies
inside `[-1/3, 1/3]`. The local energy bound is at most a constant times
`epsilon^2`, so likelihood is bounded below by a fixed positive exponential.
The interval volume is `2 sqrt(epsilon)`.

Near one use `[1-epsilon^(1/4), 1+epsilon^(1/4)]`; for
`epsilon <= 1/81` it lies inside `[2/3, 4/3]`. The order-eight local energy
again is at most a constant times `epsilon^2`, and the interval volume gives
the `epsilon^(1/4)` lower power.

These bounds establish local two-sided orders when paired with the previous
cutoff upper bounds. They do not give exact coefficients or a global posterior
selection statement.
