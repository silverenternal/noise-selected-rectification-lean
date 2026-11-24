# Ambient C¹ uniform first variation: cosine family

The Lean file `N3ProfileAmbientC1NoCommonModulusObstruction20260927.lean`
formalizes the smooth unit bounded-Lipschitz family and the posterior
counterexample.

\[
 f_\delta(s,h)=\frac{\delta}{2}(1-\cos(h/\delta)),\qquad 0<\delta\le1.
\]

It proves `∂ₕfδ(s,0)=0`, `fδ(s,0)=0`, and
`fδ(s,δπ)/(δπ)=1/π`, as well as the quantified failure of any common
quadratic normal Taylor constant.

The compiled theorem `no_uniform_ambient_normalC1_first_variation` closes
the counterexample for the literal periodic-profile posterior. Put `δ=ε`,
and let `Pε` denote
`profileClassPhysicalPosteriorExpectation profile ε`. The candidate first
variation from the pointwise theorem, evaluated at `fε`, is

\[
 C(f_\varepsilon)=
 \frac{\text{rootWeightedCoefficient}(f_\varepsilon)}{L},
 \quad L=\text{profileSheetFirstCoefficient}>0,
\]

because the sheet coefficient is zero. The root coefficient is `O(ε)`:
every root value lies between zero and `ε`, and the positive root coefficients
have finite total mass. Hence `C(fε)→0`.

The physical density and `fε` are nonnegative. The sheet contribution to the
*normalized* numerator is exactly

\[
 \frac{c\varepsilon^2}{2}
 \int_{\mathbb R^2}
   \text{sheetScaledDensity}(\text{profile},\varepsilon,p)
   (1-\cos p_2)\,dp,
\]

where `c=standardGaussianNormalizingConstant 2>0`. The exact scaling identity
is `physicalSheetWeightedMass_eq_scaled`; the factor `ε` from the test appears
after substituting `h=εp₂`. The kernel converges pointwise to `sheetLimit`,
and the product is dominated by twice the integrable Gaussian majorant from
`integrable_sheet_gaussian_majorant`. Dominated convergence therefore gives a
limit

\[
 J=\int_{\mathbb R^2}\text{sheetLimit}(\text{profile},p)
          (1-\cos p_2)\,dp>0.
\]

Strict positivity follows because `sheetLimit` is strictly positive
everywhere and `1-cos p₂` is positive on an open set, for instance near
`p₂=π`. The full evidence divided by `ε` tends to `L>0`. Consequently

\[
 \liminf_{\varepsilon\downarrow0} P_\varepsilon(f_\varepsilon)/\varepsilon
 \ge cJ/(2L)>0,
\]

while `C(fε)→0`. Thus a uniform first variation over *all* ambient unit BL
tests with a continuous normal derivative trace fails. Lean proves each
ingredient: `cosineSheetMoment_tendsto` by dominated convergence,
`cosineSheetMoment_limit_pos`, `physical_cosine_numerator_sheet_lower`,
`cosine_root_coefficient_tendsto_zero`, the eventual quantitative gap
`cosine_posterior_first_variation_uniform_gap`, and the final negation
`no_uniform_ambient_normalC1_first_variation`.
