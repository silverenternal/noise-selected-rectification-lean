# N1: explicit sheet inverse, Jacobian, and original-allocation density

Lean file: `N1PeriodicExplicitNonlinearSheetInverseDensity20260927.lean`.

For the actual-residual sheet chart `H(x,y)=(y(y-1),x)` on `|y|<1/2`, the
image is exactly `(-1/4,3/4) × ℝ`. The inverse is

\[
H^{-1}(q,t)=\left(t,\frac{1-\sqrt{1+4q}}2\right),
\qquad -\tfrac14<q<\tfrac34.
\]

Lean proves both inverse identities on the stated source/image. The forward
absolute Jacobian at the inverse is `sqrt(1+4q)`, so the image-side inverse
Jacobian is `1/sqrt(1+4q)`. These formulas use the actual Fréchet derivative
and the actual nonlinear residual normal coordinate.

The transformed Gaussian prior is bounded by
`exp(-t²/2)/sqrt(1+4q)`. For positive `ε`, the transformed finite-noise
posterior density is bounded pointwise by

\[
\frac{e^{-t^2/2}e^{-q^2/(2\varepsilon^2)}}{\sqrt{1+4q}}.
\]

On the safe normal window `q ≥ -3/16`, Lean proves the simpler bound with
constant `2` in place of the inverse square root. The bound on the full
image retains the integrable endpoint singularity; this file does **not**
derive a new endpoint-specific tail estimate or a first/second-order
asymptotic expansion from it.

`originalSelectedSheetCell_posterior_integral_eq_nonlinearImage` proves an
exact finite-noise identity between the actual posterior integral on each
**original disjointified selected physical sheet cell** and the integral of
the explicit inverse density over that cell's new chart image. The removed
closed-strip boundary has planar Lebesgue measure zero. Summing those exact
identities and applying the previously proved original sheet budget yields
`originalSelectedSheet_nonlinearImage_tsum_mass_le_sharpBudget`:

\[
\sum_n\int_{H(C_n\cap U)}\rho_\varepsilon^{H}
\le \varepsilon\,\texttt{periodicSharpSheetGaussianBudget}.
\]

Thus an `O(ε)` **total selected-sheet mass budget is proved** for this new
image representation, with the same physical allocation and the existing
sharp constant. This is not an omitted-cell tail bound, an isolated-root
budget, a `G_q` comparison, or uniformity of the original `Classical.choose`
chart/source. Cross-component image accounting remains separate.

Verification from repository root:
`lake env lean Research/NoiseSelectedRectification/N1PeriodicExplicitNonlinearSheetInverseDensity20260927.lean`.
All printed axioms are only `propext`, `Classical.choice`, and `Quot.sound`;
there is no `sorry` or custom axiom.
