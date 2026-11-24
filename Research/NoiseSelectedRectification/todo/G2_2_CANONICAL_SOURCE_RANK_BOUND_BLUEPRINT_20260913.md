# Actual reciprocal-grid source and allocation rank bound

Use the existing reciprocal-grid canonical COV certificate at a literal
stratum point. It provides a positive Jacobian lower bound on the entire
source ball, source inclusion, and the actual forward square chart. Do not
replace that source by a smaller inverse-chart cell.

Take the continuous chart image of the closed source ball as a compact
superset of the source image. Its projected Gaussian integral satisfies
the already proved normal-rank epsilon scaling. The COV identity and the
certificate's Jacobian lower bound bound the actual Gaussian-prior
likelihood integral over the source by a fixed multiple of this compact
image Gaussian integral. Positivity and set-integral monotonicity then
transfer the estimate to the existing canonical allocated cell that lies
inside this exact source.

The resulting constant may depend on the canonical source/index and prior,
but must be derived without chart/budget assumptions. No cross-cell uniform
constant, intrinsic charge comparison, or summability claim is permitted.
Focused Lean checks and printed axioms are required.
