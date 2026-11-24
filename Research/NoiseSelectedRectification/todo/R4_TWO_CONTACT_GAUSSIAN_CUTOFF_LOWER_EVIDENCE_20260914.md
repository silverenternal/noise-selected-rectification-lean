# R4 weighted quartic-cutoff lower bound evidence

Module: `P2TwoContactGaussianCutoffLower.lean`

The theorem
`VPSP.P2TwoContactGaussianCutoffLower.gaussian_one_contact_cutoff_mass_lower`
formally proves that for `0 < epsilon <= 1/81`,

```text
(sqrt(2 pi))^-1 exp(-8/9)
  * 2 exp(-(256/81)/2) epsilon^(1/4)
<= integral_[2/3,4/3] gaussianPDFReal(0,1,x) likelihood_epsilon(x) dx.
```

The proof constructs integrability of the weighted likelihood by domination
by the normalized Gaussian density, uses the established uniform density
floor, and applies set-integral monotonicity.

The declaration's printed axiom boundary is exactly:

```text
propext, Classical.choice, Quot.sound
```

No `sorry`, custom axiom, or `sorryAx` is used.
