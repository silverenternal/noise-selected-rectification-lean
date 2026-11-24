# R4 weighted quartic-cutoff lower bound blueprint

## Atom

For the residual `x^2 (x - 1)^4`, prove a lower bound for the *actual*
fixed `N(0,1)`-weighted likelihood on the fixed cutoff
`[2/3, 4/3]`.

## Inputs already formalized

`P2TwoContactLocalization.one_contact_cutoff_mass_lower` proves that, for
`0 < epsilon <= 1/81`, the unweighted cutoff mass is bounded below by

```text
2 exp(-(256/81)/2) epsilon^(1/4).
```

`P2TwoContactLocalization.gaussian_density_lower_on_one_cutoff` proves the
uniform density floor

```text
(sqrt(2 pi))^-1 exp(-8/9)
```

on the same cutoff.

## Lean bridge

Multiply the density pointwise inequality by the nonnegative likelihood,
then apply `setIntegral_mono_on`.  Pull the constant out of the set integral
and multiply the already-proved unweighted lower bound by its nonnegative
value.

## Scope

This is a local lower bound.  It does not say the quartic cutoff exhausts the
global evidence or establish normalized posterior selection.
