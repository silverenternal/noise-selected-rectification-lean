# R5 clean Gaussian nonproper boundary: evidence

`R5CleanGaussianNonproperBoundary.lean` exposes four checked theorems:

- `escaping_prior_is_genuine_gaussian_density` records integrability and
  strict positivity of the actual standard Gaussian density.
- `escaping_integer_fibre_is_clean` records global smoothness and the
  nonzero derivative at every integer root.
- `clean_gaussian_nonproper_boundary` joins the independently certified
  non-summable physical branch budget with non-tightness of the normalized
  posterior sequence.
- `exists_clean_gaussian_nonproper_boundary` is the compact reusable
  conjunction.

The underlying non-tightness proof uses the actual evidence and normalized
`withDensity` posterior measure from the P1 modules.  It is not derived from
divergence of a formal coefficient series.  The budget and tightness failures
remain separate conclusions, so no implication between them is silently used.

Focused compilation and the transitive axiom report are recorded in
`R5_CLEAN_GAUSSIAN_NONPROPER_BOUNDARY_CHECK_20260914.log`.
