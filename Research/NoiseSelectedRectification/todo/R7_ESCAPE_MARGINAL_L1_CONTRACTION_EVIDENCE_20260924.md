# R7 normal-marginal to escape `L¹` contraction — evidence

**Artifact:** `R7NormalMarginalL1Contraction20260924.lean`

The kernel-checked theorem
`integral_norm_normalMarginal_sub_le` proves for arbitrary S-finite product
reference measures and product-integrable real densities `f`, `g` that

\[
\int \left|\int f(x,y)dy-\int g(x,y)dy\right|dx
\le \int |f(x,y)-g(x,y)|d(x,y).
\]

Its proof obtains almost-everywhere fibre integrability from
`Integrable.prod_right_ae`, applies the norm-of-integral inequality on each
fibre, then uses `integral_mono_ae` and `integral_prod`.  `#print axioms`
reports only `propext`, `Classical.choice`, and `Quot.sound`.

This is a generic real-valued middleware theorem.  It has not yet identified
R7's ENNReal D/Q normal marginals after `toReal`, nor transported the resulting
base integral through escape coordinates; therefore it does not itself assert
an R7 escape `L¹` convergence, conventional TV, Scheffé, or a manuscript
claim.

Registration and unified replay passed:

- `lake build Research.NoiseSelectedRectification.R7NormalMarginalL1Contraction20260924`;
- trusted boundary: 14,451 VPSP declarations;
- shell check and `git diff --check`: passed;
- coverage: 537 cited / 1,145 import closure / 0 missing / 0 uncovered;
- snapshot `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_r7_marginal_l1.json`, SHA-256
  `f24a911594a5eb0c5357eec45d3defed29da25ad8d716de2537a23bc5af9eddf`.
