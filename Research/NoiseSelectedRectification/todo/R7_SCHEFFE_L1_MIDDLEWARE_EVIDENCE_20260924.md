# R7 Scheffé `L¹` middleware — stages 03→05 evidence

The focused source proves
`tendsto_integral_abs_sub_zero_of_ae_tendsto_of_nonneg_of_integral_eq`, a
fixed-measure equal-mass Scheffé lemma for nonnegative real densities.

Validation:

```text
lake env lean \
  Research/NoiseSelectedRectification/R7ScheffeL1Middleware20260924.lean
```

passed.  The printed theorem depends exactly on `propext`,
`Classical.choice`, and `Quot.sound`.

Stage 05 provides the general `L¹` conversion tool only.  This scoped result
does not establish the R7-specific a.e. hypothesis or instantiate the exact
escape densities, so it does not yet close the actual posterior-to-uniform
conventional setwise-TV limit.
