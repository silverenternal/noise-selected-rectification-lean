# R4 Gaussian weighted quadratic-cutoff upper bound

Status: `in_progress` atom, Lean implementation submitted for focused checking.

For the residual `x^2 (x - 1)^4`, define the actual standard-Gaussian weighted
quadratic-cutoff evidence on `[-1/3, 1/3]`.  The target is the explicit bound

`Q(epsilon) <= (sqrt (2*pi))^{-1} * (epsilon / sqrt (256/6561))^(1/2) * C_2`.

The proof factors into two checked atoms:

1. `gaussianPDFReal 0 1 x <= (sqrt (2*pi))^{-1}`, from `exp (-x^2/2) <= 1`.
2. Pointwise multiplication by the nonnegative likelihood and integration over
   the cutoff, followed by the existing unweighted `zero_contact_cutoff_mass_le`.

This is an upper bound for one fixed local cutoff only.  It does not establish
the full evidence decomposition or normalized selection by itself.
