# R4 two-contact matching lower bounds evidence

The checked source `P2TwoContactLocalization.lean` contains:

- `zero_contact_cutoff_mass_lower`, for `0 < epsilon <= 1/9`, with lower
  bound `2 exp(-(65536/6561)/2) sqrt(epsilon)`;
- `one_contact_cutoff_mass_lower`, for `0 < epsilon <= 1/81`, with lower
  bound `2 exp(-(256/81)/2) epsilon^(1/4)`.

Together with `zero_contact_cutoff_mass_le` and
`one_contact_cutoff_mass_le`, these certify matching local powers for the
two distinct contacts. The upper constants come from full-line monomial
scaling; the lower constants use only explicit shrinking subintervals.

No partition of the full line, exterior-tail control, normalized posterior
ratio, or global selection conclusion is included.

Validation is saved in `R4_TWO_CONTACT_LOWER_BOUNDS_CHECK_20260914.log`.
