# R4 cutoff-mass bounds evidence

`P2TwoContactLocalization.lean` now checks:

- `integral_coefficientMonomialLikelihood`: exact whole-line coefficient-kernel scaling;
- `setIntegral_coefficientMonomialLikelihood_le`: a reusable restriction upper bound;
- `zero_contact_cutoff_mass_le`: actual quadratic-contact mass is bounded with power `epsilon^(1/2)`;
- `one_contact_cutoff_mass_le`: actual quartic-contact mass is bounded with power `epsilon^(1/4)`.

These are one-sided bounds only. They do not establish matching lower bounds,
exact local coefficients, or global posterior selection. Validation is in
`R4_TWO_CONTACT_CUTOFF_BOUNDS_CHECK_20260914.log`.
