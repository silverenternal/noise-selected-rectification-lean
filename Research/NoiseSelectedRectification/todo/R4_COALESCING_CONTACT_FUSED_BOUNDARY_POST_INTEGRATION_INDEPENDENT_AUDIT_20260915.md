# R4 fused-boundary post-integration independent audit

Status: **passed for the displayed scalar theorem and source reproducibility;
`priority_unverified`.**

This is an independent post-integration check of the active source
`manuscript/r4_coalescing_contact/main.tex`, performed against the complete
proof record `R4_COALESCING_CONTACT_FUSED_BOUNDARY_EVIDENCE_20260914.md` and
the earlier mathematical audit
`R4_COALESCING_CONTACT_FUSED_BOUNDARY_INDEPENDENT_AUDIT_20260914.md`. It
checks that the integrated Theorem `thm:fused` says exactly what F1--F4 prove,
and that its compiled theorem page displays those statements. It does not
perform a priority search, identify a Q2 venue, or produce a submission
package.

## Source identity and statement comparison

The copied active input had SHA-256

```text
5d4b11df82a5921be406d1f3d1e873f310b252313a899390713aabcf5c6b688b
```

The integrated theorem at source lines 142--213 uses the same literal scalar
kernel and definitions as the evidence record:

```text
p = m + n
h_t(y) = exp(-y^(2m) (y-t)^(2n) / 2)
H(t) = integral_R h_t(y) dy
C_p = H(0)
b_(m,n) = 2 exp(-2^(2n-1))
J_(m,n) = integral_R q_(m,n)(y) dy.
```

Its displayed canonical estimates are exactly F1 and F2, including the
restriction `abs(lambda) <= 1` and the convention `d_TV = norm_1 / 2`:

```text
abs(H(lambda) - C_p) <= J_(m,n) abs(lambda)
d_TV(Pi_lambda, Pi_0) <= J_(m,n) abs(lambda) / b_(m,n).
```

The actual-law conclusion uses the same subcritical path
`lambda = tau / delta_epsilon -> 0`, and its two Lipschitz estimates are
exactly F4. The qualitative actual-law conclusion is F3. The integrated
source imposes global Lipschitzness only on the quantitative rates; it makes
no rate claim for merely bounded continuous `rho`.

## Independent mathematical cross-check

For `abs(t) <= 1`, direct differentiation produces

```text
partial_t h_t(y) = n y^(2m) (y-t)^(2n-1) h_t(y).
```

On `abs(y) <= 2`, its absolute value is at most
`n 2^(2m) 3^(2n-1)`. On `abs(y) > 2`, `abs(y-t) >= abs(y)/2` gives the
exponent bound `exp(-2^(-2n-1) abs(y)^(2p))`, while
`abs(y-t) <= abs(y)+1` gives the polynomial factor in `q_(m,n)`. Thus the
integrable derivative envelope and the mean-value theorem yield F1.

For `abs(lambda) <= 1` and `abs(y) <= 1`, the exponent is no greater than
`2^(2n-1)`. Integration over `[-1,1]` gives the stated denominator floor.
For nonnegative integrable `f,g` with `A = integral f` and `B = integral g`,

```text
norm_1(f/A - g/B) <= 2 norm_1(f-g) / A.
```

After division by two for total variation, this gives F2 with exactly the
printed factor. Applying the compact-transition `L^1` estimate
`L_rho M_1 delta_epsilon`, the eventual lower normalizer
`rho(0)b_(m,n)/2`, and then F2 yields F4. The same triangle argument without
the Lipschitz rate yields F3. This independently agrees with the earlier
F1--F4 audit; no theorem/proof mismatch was found.

## Isolated source replay and visual check

The input was copied to an otherwise empty temporary directory and compiled
twice:

```sh
pdflatex -interaction=nonstopmode -halt-on-error \
  -output-directory /tmp/nsr_r4_fused_independent_rRBkoj \
  /tmp/nsr_r4_fused_independent_rRBkoj/main.tex
```

The final copied PDF had SHA-256

```text
fb1b963dbea7eed6f2e1d3bb4928300221eb23505157f35614e42d3d76cfc39a
```

The selected final-log scan found no `LaTeX Warning`, undefined citation or
reference, overfull/underfull box, `LaTeX Error`, or TeX error marker.
`pdfinfo` reported the expected title, five A4 pages, and no encryption.
`pdffonts` reported every listed font embedded. Theorem page 3 was rendered
at 160 dpi and visually inspected: the F1/F2 display, F4 rate, derivative
formula, normalizer inequality, and closing proof mark are legible and fit
within the page. The extract also shows the transition theorem reference as
resolved to Theorem 1.

## Decision and boundary

The active source faithfully integrates the scoped fused-boundary theorem and
its F1--F4 proof record. This closes the post-integration independent audit
for that scalar result only. The readable direct-comparator, journal-rank,
author/publisher-format, novelty, and submission-readiness gates remain open;
R4 remains `priority_unverified`.
