# N2: explicit isolated-root COV on the original selected allocation

Lean files:

- `N2PeriodicExplicitIsolatedCOV20260927.lean`
- `N2PeriodicExplicitIsolatedOriginalAllocationCOVBridge20260927.lean`
- `N2PeriodicExplicitIsolatedInverseDensity20260927.lean`
- `N2PeriodicExplicitIsolatedCountableImageAssembly20260927.lean`

The new explicit chart on the upper strip `1/2<y<3/2` is

\[
K(x,y)=(x,y(y-1)),\qquad
K^{-1}(t,q)=\left(t,\frac{1+\sqrt{1+4q}}2\right).
\]

Its second coordinate is literally the second component of the true
periodic residual. Its first coordinate is physical `x`, so this is an
explicit **replacement** COV chart and not the original
`rankSelectedOrthogonalProductChart` or the full nonlinear forward map.
The image of the whole upper strip is `ℝ × (-1/4,3/4)`; the true derivative
determinant is `2y-1` and the inverse-Jacobian factor is
`1/sqrt(1+4q)`. The chart is injective, `C¹`, strictly differentiable, and
satisfies the exact two-dimensional area formula on any Borel subcell.
Every actual isolated root `(n,1)` has the same radius-`1/2` COV source ball,
independent of `n : ℤ`.

`originalSelectedIsolatedPairSet_subset_explicit_source` proves that the
**entire original disjointified isolated-label subunion** lies in the upper
strip. This uses the already established bound that each actual original
least-grid isolated source radius is at most `1/2`; it does not assume a
uniform *lower* radius for the original `Classical.choose` sources.
`originalSelectedIsolatedPairSet_explicitCOV` and
`originalSelectedIsolatedPairSet_posterior_integral_eq_explicitImage` then
prove exact COV and finite-noise posterior-density transport on that same
original physical subunion. The Gaussian normalization constant is kept
explicit when transporting the previously proved original-label likelihood
charge to the new image.

`originalIsolatedOwnerPairCell` intersects each original selected owner
index `n` with this original isolated-label subunion. These are Borel,
pairwise disjoint, and their union is exactly that subunion. Because `K` is
injective on the whole upper strip, their images are Borel and pairwise
disjoint. `originalIsolatedOwnerPairCell_image_integral_tsum` proves an
unconditional countable one-time image integral identity; transformed
density integrability on the union is separately proved.
`originalIsolatedOwnerPairCell_image_tsum_rankTwo` carries the original
isolation charge to the image sum:

\[
c_{\mathrm G}\sum_n\int_{K(C_n)}\rho^K_\varepsilon
\le C_{\mathrm{iso}}\varepsilon^2,
\]

where `c_G = standardGaussianNormalizingConstant 2 > 0` and `C_iso` is the
exact existing constant from
`originalSelectedIsolatedLabelUnion_likelihood_rankTwo`. Thus the genuine
original selected isolated-label family has an explicit-chart `O(ε²)`
countable image budget. This is a re-expression of the existing charge, not
a new stronger asymptotic estimate.

The original selected sheet and isolated-label physical sets are handled
without reassigning owner indices. Their **untagged chart images are in two
different coordinate conventions** and may overlap as subsets of `ℝ²`.
A single joint image-side density or multiplicity theorem must use a tagged
disjoint union or prove an additional cross-chart accounting identity. This
file does not establish equality with old canonical chart images, a bound
for sheet-labelled points in the isolated strip, or a new global nonescape
theorem.

Focused verification from the repository root: run `lake env lean` on each
of the four files above in dependency order. The printed axiom sets for the
principal theorems contain only `propext`, `Classical.choice`, and
`Quot.sound`; no `sorry` or custom axiom is used.
