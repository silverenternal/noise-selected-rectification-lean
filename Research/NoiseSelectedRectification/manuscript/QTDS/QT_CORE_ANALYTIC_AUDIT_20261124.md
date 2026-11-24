# QTDS core selection: independent analytic check

Scope: the current working `main.tex`, particularly the standing profile
assumptions, Figure 1, Lemmas `sheet-scaling`, `root-cells`,
`exterior-suppression` and `geometry`, and Propositions `posterior-assembly`
and `compact-containment`. This is a model-assisted mathematical review, not
independent human review, a Lean proof, a priority claim, or a check of the
whole dynamics section. The manuscript may change after this snapshot.

## Scope and empty zero sets

The main theorem's standing assumptions explicitly say `Z_g` is **nonempty**.
The theorem should therefore not be advertised as already covering zero-free
profiles. Appendix E's separate continuous-profile branch criterion covers
such profiles without importing the main theorem's nonempty-root or uniform
exterior-gap assumptions. For example `g=1` has `Z_g=∅`, gives `A_g=1/√2`
and `B_g^br=0`, and the second-band mass is exponentially small.

A more discriminating zero-free example is `g(x)=exp(-x²)`: it is smooth and
bounded, but has no uniform positive exterior gap. Its zero set has Gaussian
measure zero, so the Appendix E criterion gives the sheet weak limit. Yet for
`t↓0`, the standard Gaussian tail asymptotics give

`P(|g(X)|≤t) ~ sqrt(2/π) t^(1/2) / sqrt(log(1/t))`,

which is not `O(t)`. The appendix's whole-second-band criterion then shows
that its mass is not `O(ε)`. This example and asymptotic were subsequently
added to the working appendix and have been checked against the Gaussian
Mills ratio. This does not contradict the main theorem, which explicitly
assumes a nonempty zero set, and confirms that qualitative selection alone
does not supply the claimed linear band rate. Since the main text defines
`dist(x,Z_g)` for nonempty `Z_g`, describing the empty-root example as
outside the main theorem avoids relying on an unstated empty-infimum
convention when discussing the exterior-gap hypothesis.

## Figure 1: actual hypotheses

The generating script uses `g_a(x)=(1+(1/4)tanh x)sin x`, as stated in
the figure caption. It is smooth and bounded, with amplitude between `3/4`
and `5/4`, and zeros exactly `π Z`. One explicit valid tuple is

`d=π`, `ρ=1/5`, `c=3/(2π)`, `η=(3/4)sin(1/5)`.

Here `ρ<d/4` and `ρ≤1/4`. On `|u|≤ρ`,
`|sin u|≥2|u|/π`; away from the root neighborhoods,
`|sin x|≥sin ρ`. These imply the literal common coercivity and exterior-gap
conditions. The plotted contour energy is exactly
`y²(g_a(x)²+(y−1)²)`. The order panel is labeled as an illustration, not a
numerical estimate, and the flow panel uses the displayed exact scalar flow.

The proof of `prop:aperiodic-family` explicitly observes that `a` is not
periodic, but could state why the **product** is not periodic. Any period of
`g_a` maps its zero set `π Z` to itself, so it is `mπ` for an integer `m`.
For odd `m`, the sine changes sign while the amplitude is positive; for a
nonzero even `m`, equality would force `a(x+mπ)=a(x)` off the discrete zero
set, contrary to the strict monotonicity of `tanh`. Thus this concrete
profile is indeed nonperiodic. The working manuscript was subsequently
updated with this argument, which has been checked. The original result was
correct; this was an expository proof completion rather than a counterexample.

## Root-cell and exterior estimates

For `I_z=(z−ρ,z+ρ)×(1−ρ,1+ρ)`, `|u|,|v|<ρ`, and
`a=(1−ρ)² min(c²,1)>0`, the exact identity yields

`|F_g(z+u,1+v)|² ≥ a(u²+v²)`.

Using `(z+u)²≥z²/2−u²`, the Gaussian prior contributes at most
`(2π)^(-1) exp(-z²/4+ρ²/2)`. Extending the residual integral to all of
`R²` gives the manuscript's constant `C_g=exp(ρ²/2)/a` and
`∫_{I_z}p_ε ≤ C_g exp(-z²/4) ε²`, for every `ε>0`. Uniform separation
gives at most `ceil(1/d)+1` roots in each unit interval and the asserted
summable packing series. No uniform bound on derivatives of `g` is needed
for this step beyond the explicitly assumed common coercivity.

For the figure profile and the tuple above, `C_g≈6.99235`. As a diagnostic,
128-point tensor Gauss–Legendre quadrature for roots `0,π,2π,4π` and
`ε∈{0.02,0.1,1}` gave actual-integral/upper-bound ratios from about
`5.1e-19` to `0.0873`. This finite calculation neither proves the global
bound nor certifies quadrature error; the preceding inequalities do.

Outside `S_ρ` and the root cells, either `|y−1|≥ρ` and `|y|≥ρ`, so
`|y(y−1)|²≥ρ⁴`, or `|y−1|<ρ` and the exterior hypothesis gives
`|yg(x)|²≥(1−ρ)²η²`. Their minimum is positive. As `T^c⊂S_ρ^c`,
the displayed exponential complement estimate follows on integrating the
normalized Gaussian prior. The root cells are disjoint from `T` because
`ρ≤1/4`, so the sheet, cell union and complement do give the stated exact
physical decomposition up to null boundaries.

## Normalizer, tightness and quantifiers

The moving-domain sheet change of variables has the integrable majorant
`C exp(-s²/2-u²/8)`. Its limit gives the positive coefficient `A_g`;
the cell and complement bounds are `O(ε²)` and `o(ε)`. Consequently the
quotient proof establishes weak/BL convergence and the *root-cell union*
mass `O(ε)`. The isolated fibre itself has ambient probability zero for
each positive `ε`; it should not be described as having positive `O(ε)`
mass. The current abstract and conclusion identify the cell union.

For every target tail tolerance, `prop:compact-containment` first chooses
fixed `R,N` and then sufficiently small `ε_δ≤1`, using Gaussian sheet tail,
root packing tail, and exponential complement. Its finite retained cells
are compact after closure. To pass from this asymptotic tightness to the
stronger fixed interval `0<ε≤ε_0`, the current manuscript separately bounds
the subfamily `ε_δ≤ε≤ε_0` by the Gaussian prior divided by
`Z_{ε_δ}>0`, since `Z_ε` is nondecreasing. This closes the quantifier
gap in the older audit.

`e_ρ` is used by the earlier complement lemma before its explicit
definition in the subsequent geometry section. The cross-reference/build
is valid, but introducing it before the lemma, or explicitly referring
forward to its definition, would make this statement easier to read.
This is an editorial issue, not a changed estimate.

Within the scope checked, no substantive counterexample to the stated core
selection theorem was found. The zero-free discussion, finite numerical
diagnostic and present review do not establish uniqueness, prior-art
priority, journal readiness or independent human approval.
