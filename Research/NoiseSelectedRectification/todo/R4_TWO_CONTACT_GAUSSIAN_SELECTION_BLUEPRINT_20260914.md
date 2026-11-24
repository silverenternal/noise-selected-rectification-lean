# R4 two-contact Gaussian selection blueprint

Status: `in_progress` (atomic selection theorem targeted).

For the explicit residual `x^2 (x - 1)^4` under the fixed standard Gaussian
prior, split the literal evidence into the quadratic cutoff, quartic cutoff,
and their complement.  Use the existing quadratic `O(epsilon^(1/2))` upper
bound, quartic positive `epsilon^(1/4)` lower bound, and exterior/quartic
ratio limit.  The `P2ThreeRegionSelection` algebra then gives convergence of
the normalized quartic cutoff evidence to one.

Scope: this is one explicit fixed-prior, fixed-cutoff model.  It does not
assert an NSR-S universal theorem or a general contact-order theorem.
