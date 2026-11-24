# R2 scale-local lower sublevel mass to Gaussian evidence

Let `V(t) = mu {rho <= t}` and `Z(epsilon) = integral exp(-rho^2/(2 epsilon^2))` for a measurable nonnegative residual. The existing R2 module gives a shell-based upper estimate from `V(t) <= C t^q`. This atom supplies the complementary lower direction at an arbitrary fixed scale `a >= 0`.

For `epsilon > 0`, monotonicity of the Gaussian likelihood on `{rho <= a epsilon}` gives

`V(a epsilon) exp(-a^2/2) <= Z(epsilon)`.

Consequently, a scale-local lower bound `c epsilon^q <= V(a epsilon)` implies

`exp(-a^2/2) c epsilon^q <= Z(epsilon)`.

The same implication is formalized on the punctured small-noise filter, so a
lower sublevel power law that only holds eventually still transfers without
choosing an unrecorded cutoff.

Together with the existing local upper power law, this yields a finite-noise two-sided sandwich whose exterior exponential is retained explicitly. This is a reusable Laplace/sublevel comparison atom. It does not claim an asymptotic equivalence, a new Tauberian result, or an NSR-S global conclusion.
