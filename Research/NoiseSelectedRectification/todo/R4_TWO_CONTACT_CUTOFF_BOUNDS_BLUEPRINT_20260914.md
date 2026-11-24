# R4 cutoff-mass bounds blueprint

This follow-up uses the existing two-contact pointwise localization on
`[-1/3, 1/3]` and `[2/3, 4/3]`.

For positive `c`, identify `exp(-c x^(2k)/(2 epsilon^2))` with the monomial
likelihood at noise `epsilon / sqrt(c)`. The exact whole-line monomial mass
then bounds every restricted nonnegative integral. Applying the local upper
sides gives checked upper powers `epsilon^(1/2)` and `epsilon^(1/4)`.

Matching lower bounds and exact cutoff coefficients remain open; they require
a shrinking-subinterval or rescaled-tail argument.
