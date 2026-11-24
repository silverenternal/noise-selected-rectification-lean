# R4 two-contact localization evidence

Formal source: `P2TwoContactLocalization.lean`.

The checked declarations establish:

- `standard_contact_neighborhoods_disjoint` for the two cutoffs;
- `zero_contact_residual_sandwich`, bounding the squared energy by positive
  multiples of `x^4` near zero;
- `one_contact_residual_sandwich`, bounding it by positive multiples of
  `(x - 1)^8` near one;
- `two_contact_localization` and `two_contact_localization_at_one`, which
  turn those bounds into pointwise Gaussian kernel sandwiches.

The relevant monomial degrees are two and four. The independently checked
homogeneous scaling theorem in `P2HighOrderContactScaling` assigns their full
line masses the powers `epsilon^(1/2)` and `epsilon^(1/4)` respectively.
This evidence therefore certifies the correct local comparison scales, not an
exact cutoff coefficient and not a global posterior theorem.

Validation command:

```text
lake env lean Research/NoiseSelectedRectification/P2TwoContactLocalization.lean
```

The resulting log is `R4_TWO_CONTACT_LOCALIZATION_CHECK_20260914.log`. Its
axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.
