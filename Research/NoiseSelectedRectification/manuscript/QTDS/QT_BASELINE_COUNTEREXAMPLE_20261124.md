# QTDS baseline dynamics: counterexample search and scoped checks

Date: 2026-11-24. Reviewed `working-review-draft/main.tex` at the stated
assumptions of Proposition `prop:global-basin-strip` and Theorems
`thm:supercritical-diagonal`, `thm:supercritical-paths`, and
`thm:subnoise-entrance`. This is an independent model-assisted technical
check and finite numerical diagnostic, **not an independent human review**.
No counterexample was found under the stated assumptions. The initial-law
convergence from the manuscript's `H_g` theorem is an input here, not
re-proved by these tests.

## Exact basin and boundary

For `p(y)=y(y-1)`, the scalar basin is exactly `(-1,2)`: `p(-1)=p(2)=2`,
`p(y)>y` for `y>2`, and `y<-1` maps above 2. For `0<y<1`, the identity
`p²(y)=y(1-2y²+y³)` yields monotone positive even iterates to zero;
`(1,2)` enters `(0,1)` or hits zero after finitely many iterations, and
`(-1,0)` maps into `(0,2)`. The exceptions `0,1` are captured. For a
globally bounded `g`, `|x_(n+1)|<=||g||∞ |y_n|` gives the planar basin,
including arbitrary unbounded `x_0`; the first step is controlled by the
global bound on `g`, not a bound on `x_0`.

The boundedness hypothesis is not cosmetic. Set `g(x)=x²`, `y_0=1/2` and
`x_0>4`. The base orbit remains in `[-1/2,1/2]` and tends to zero; moreover
`|y_(n+1)|=|y_n||1-y_n| >= |y_n|/2`, so
`|y_n|>=2^(-(n+1))`. With `a_n=log |x_n|`,
`a_(n+1)>=2a_n-(n+1)log 2`. Induction yields

`a_n >= 2^n(log x_0-2 log 2)+(n+2)log 2 -> +infinity`.

Thus the planar orbit fails to approach the origin even though the base
does. This example violates the manuscript's **explicit** global boundedness
assumption; it does not refute the stated basin theorem.

## Supercritical diagonal and path laws

For any fixed `0<delta<=|u|<=R`, sufficiently small `eps` puts
`z_0=eps*u` in the region where `z_(j+1)=z_j(1-2z_j²+z_j³)` keeps its
sign and decreases its absolute value. Analytic expansion on a fixed
neighborhood gives

`z_j^(-2)=eps^(-2)u^(-2)+4j+O(j eps R)`,

with a constant independent of the terminal index `j`. Thus arbitrary
supercritical sequences `N_eps eps²->infinity` are covered: the initial
reciprocal-square term vanishes after division by `N_eps`; the accumulated
error remains relative `O(eps)` even if `N_eps` is very large. The odd
step `p(z)=-z(1-z)` supplies the sign flip, while bounded `g` and
continuity at zero give `x_n/y_n -> -g(0)` for the late nonzero iterates.
The annulus restriction excludes division at `u=0` and is removed in
probability using tightness and the atomless normal marginal asserted by
`H_g`. Along parity-varying sequences the signed joint law with `U` has
no single parity-independent limit in general; the stated **marginal**
two-atom law does because the normal marginal is symmetric. The paired
path theorem separately fixes even and odd paths and only uses `[a,b]`
with `a>0`, avoiding the singular `t=0` limit.

Both hypotheses matter: at critical scale `N_eps eps² -> 1` the nontrivial
finite-time limit retains the initial `u`, and if `U` had a positive atom
at zero the annulus truncation would not be justified. Neither is a
counterexample to the stated theorem.

## First entrance at a sub-noise scale

For `h_eps/eps->0`, the trial times
`m_eps^± ~ (1/2±eta) h_eps^(-2)` satisfy `m_eps^± eps²->infinity`.
The reciprocal-square identity and its uniform relative error yield the
displayed trial-time limits, including odd indices. For the no-earlier-hit
direction, `q_eps=2 ceil(m_eps^-/2)` is the first **even index not smaller**
than `m_eps^-`. Monotonicity of even magnitudes bounds all earlier even
iterates below by the value at `q_eps`; odd magnitudes are bounded below by
`(1-eps R)` times the preceding even magnitude. This checks all earlier
steps rather than only the trial time. The positive limiting density's lack
of an atom at zero and tightness justify annulus truncation.

**Suggested measurability clarification.** The theorem allows an arbitrary
assignment of the entrance time on `A^c`. To make convergence in
probability well-defined, qualify it as an arbitrary **measurable**
assignment (for example, `0` or `+infinity`, with the latter interpreted
as an extended nonnegative variable). Since `mu_(g,eps)(A^c)->0`, any two
such extensions yield the same stated simultaneous probability limit. This
is a wording/measure-theory clarification, not a counterexample to the
intended result.

## Reproducible finite-grid diagnostics

Run `python3 Research/NoiseSelectedRectification/manuscript/QTDS/QT_BASELINE_COUNTEREXAMPLE_20261124.py`.
The test takes the bounded smooth profile `g(x)=0.2+0.6 sin(pi x)`,
`x_0=0.37`, `u∈{-2,-0.4,0.4,2}`, `N_eps` chosen near `eps^-3` with
both parities, and `h_eps=eps^(3/2)`. Its deterministic probes are not
Monte Carlo samples from `mu_(g,eps)` and do not verify the `H_g` input.
For `eps=0.1,0.05,0.025,0.0125`, the largest even vector errors were
approximately `0.09577, 0.05233, 0.02739, 0.01399`, and the largest odd
errors `0.10155, 0.05412, 0.02789, 0.01412`. The ranges of `h_eps² T`
were respectively `[0.159,0.470]`, `[0.334875,0.488250]`,
`[0.419078,0.494969]`, and `[0.460037,0.497766]`. Boundary probes hit 2
at `y_0=-1,2`, exit beyond 3 outside the strip, and enter `|y|<0.01`
for the tested inside points. These finite observations are consistent
with the proofs; they do not establish convergence, exclude other
counterexamples or supply external mathematical review.
