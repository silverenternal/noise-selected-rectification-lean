# R4 three-region positive-ratio interface

Status: checked local proof atom; not a global posterior-selection claim.

For three nonnegative contributions `Q(epsilon)`, `K(epsilon)`, and
`E(epsilon)`, the module `P2ThreeRegionSelection` isolates the algebra needed
after analytic estimates have been supplied:

1. `K(epsilon) >= c epsilon^(1/4)` with `c > 0` makes `K` positive.
2. `Q(epsilon) <= A epsilon^(1/2)` implies `Q/K <= (A/c) epsilon^(1/4)`,
   hence `Q/K -> 0` at positive noise tending to zero.
3. An exterior upper envelope transfers directly to `E/K`; any separately
   proved vanishing envelope ratio yields `E/K -> 0`.
4. The normalized quartic deficit is at most `Q/K + E/K`.
5. Consequently, if both ratios tend to zero, the normalized quartic mass
   `K / (Q + K + E)` tends to one.

This deliberately separates the order comparison from the pending analytic
bridge that turns the existing cutoff likelihood estimates into weighted
Gaussian cutoff estimates and proves the exponential-envelope ratio limit.
