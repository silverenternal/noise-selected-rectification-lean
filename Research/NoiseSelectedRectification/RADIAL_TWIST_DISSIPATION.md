# Nonlinear Radial-Twist Dissipation Gate

Status: the exact transport energy, its second variation, the first nonlinear
caustic, and a quantitative strict-dissipation remainder gate are established.
Strict dissipation for the **true** OU-rectification generator is not yet
proved because the required endpoint-uniform generator remainder is open.

## 1. Exact nonlinear fibre and energy

Let `S=|X|²` for `X~γ₂`; then `S` has density
`(1/2)exp(-s/2)` on `[0,∞)`. Consider the already certified Gaussian-preserving
family

\[
T_\kappa(x)=R_{\kappa(S-4)}x,
\qquad
u(x)=\left.\partial_\kappa T_\kappa(x)\right|_{0}
=(S-4)Jx.
\]

The subtraction by four makes `u` a pure third Gaussian chaos. Its exact norm
is

\[
\|u\|_{L^2(\gamma_2)}^2
=\mathbb E[S(S-4)^2]=48-8\cdot8+16\cdot2=16. \tag{1.1}
\]

For the quadratic transport gap
`E(T)=∫|T(x)-x|²dγ₂`, radial preservation gives the fully nonlinear formula

\[
\mathcal E(\kappa)
=2\mathbb E[S\{1-\cos(\kappa(S-4))\}]
=4-4\operatorname{Re}\frac{e^{-4i\kappa}}{(1-2i\kappa)^2}. \tag{1.2}
\]

The second equality follows directly from
`E[S exp(iκS)]=2/(1-2iκ)²`, not from numerical fitting. Since
`|1-cos a-a²/2|≤|a|⁴/24` and

\[
\mathbb E[S(S-4)^4]
=3840-16\cdot384+96\cdot48-256\cdot8+256\cdot2=768,
\]

we obtain the global small-amplitude bound

\[
|\mathcal E(\kappa)-16\kappa^2|\le64\kappa^4,
\qquad \mathcal E''(0)=32. \tag{1.3}
\]

Thus this is a genuinely nonoptimal fibre direction for every sufficiently
small nonzero `κ`; the issue is whether rectification actually descends it.

## 2. Counterexample to the global inverse calculation

Put `F_t=(1-t)Id+tTκ`. For every `κ≠0`, define

\[
S_*(\kappa)=4+\frac{\pi}{|\kappa|}.
\]

At this radius the twist angle is `sign(κ)π`, hence `Tκ(x)=-x` and

\[
F_{1/2}(x)=0\qquad\text{for the entire circle }|x|^2=S_*(\kappa). \tag{2.1}
\]

Consequently `F_{1/2}` has no global single-valued inverse for any nonzero
amplitude. Any nonlinear derivation that writes conditional quantities solely
as functions of `F_t^{-1}` is false for this family, however small `κ` is.

This obstruction lies in a beyond-all-orders Gaussian tail:

\[
\mathbb P(S\ge S_*)
=e^{-2}\exp\!\left(-\frac{\pi}{2|\kappa|}\right). \tag{2.2}
\]

The collapsing circle itself is null, so (2.1) does not refute existence of a
weak conditional-expectation generator. It does refute a global-diffeomorphism
proof and forces a localized core/tail argument controlling the caustic.

## 3. Candidate generator and the second variation

Three objects must not be conflated:

1. `A_true(T)`, if it exists, is the `c↓0` derivative of the actual
   rectification endpoint map.
2. `A_cand(T)` is obtained after formally differentiating the Gaussian
   conditional density and endpoint ODE.
3. `A'_cand(Id)u` is only the linearization of item 2 in map amplitude.

For the explicit tangent `u`, direct differentiation of the candidate
heat-quotient kernel gives

\[
\iota_3(t)=-\frac12-(1-t)+2t(1-t),
\qquad
\int_0^1\iota_3(t)dt=-\frac23. \tag{3.1}
\]

This independently reproduces, rather than merely cites, the degree-three
Hermite rate. Therefore the candidate first variation is

\[
A'_{\rm cand}(Id)u=-\frac23u. \tag{3.2}
\]

The map curve itself has a controlled Gaussian expansion. The elementary
bound `|exp(ia)-1-ia|≤a²/2` and the moment `768` above imply

\[
T_\kappa-Id=\kappa u+S_\kappa,
\qquad \|S_\kappa\|_2\le8\sqrt3\,\kappa^2. \tag{3.3}
\]

If the nonlinear candidate generator satisfies the **uniform remainder
condition**

\[
A_{\rm cand}(T_\kappa)=-\frac23\kappa u+R_\kappa,
\qquad \|R_\kappa\|_2\le C_A\kappa^2, \tag{UGR-cand}
\]

then its transport-energy derivative is

\[
D_{\rm cand}(\kappa)
=2\langle T_\kappa-Id,A_{\rm cand}(T_\kappa)\rangle
=-\frac{64}{3}\kappa^2+\mathcal R_\kappa, \tag{3.4}
\]

with the explicit bound

\[
|\mathcal R_\kappa|
\le\left(8C_A+\frac{128\sqrt3}{3}\right)|\kappa|^3
+16\sqrt3 C_A\kappa^4. \tag{3.5}
\]

For `|κ|≤1`, set

\[
B(C_A)=8C_A+\frac{128\sqrt3}{3}+16\sqrt3 C_A.
\]

Then every nonzero `κ` satisfying

\[
B(C_A)|\kappa|<\frac{64}{3} \tag{3.6}
\]

has `D_cand(κ)<0`. This is a strict open-neighbourhood conclusion once
`UGR-cand` is proved; it is not an appeal to the sign of a numerical curve.

## 4. Promotion from candidate to true dissipation

To obtain the same statement for the true generator, it is enough to prove

\[
\|A_{\rm true}(T_\kappa)-A_{\rm cand}(T_\kappa)\|_2
\le C_E\kappa^2. \tag{UGR-endpoint}
\]

Equations (3.4)--(3.6) then hold with `C_A` replaced by `C_A+C_E`.
Without `UGR-cand`, only the scalar second variation (3.2) is available;
without `UGR-endpoint`, no conclusion about `A_true` is permitted.

The minimal analytic route is now precise:

- localize to `S≤4+α/|κ|` with fixed `α<π`, where the interpolation avoids
  the first caustic and its Jacobian can be controlled;
- derive the conditional-density and ODE expansion uniformly on that core;
- bound the complementary Gaussian contribution using (2.2), including the
  conditional-density denominator rather than only raw moments;
- prove the `t→1` estimate in the endpoint graph norm required by
  `UGR-endpoint`.

The exponential tail is `o(|κ|^N)` for every `N`, so the caustic is compatible
with an `O(κ²)` weighted remainder. Compatibility is not a proof: quotient
blow-up near the fold is the remaining failure mode.

## 5. Certified boundary

`GaussianMomentClosure.lean` and `RadialTwistDissipation.lean` certify:

- from the exact standard-Gaussian MGF and product law, the actual planar
  Gaussian integrals `E[S(S-4)^2]=16` and `E[S(S-4)^4]=768`;
- the exact candidate third-chaos rate `2/3`;
- strict negativity of the leading coefficient `-64κ²/3`;
- an abstract theorem turning a cubic remainder budget into strict
  dissipation;
- the positive- and negative-amplitude caustic angles and positivity of their
  squared radii;
- two explicit distinct points on each caustic circle, their common midpoint
  image, noninjectivity for every `κ ≠ 0`, and therefore nonexistence of a
  global left inverse.

It contains no `sorry`, custom axiom, or `opaque` declaration. The Lean file
does not assert `UGR-cand`, `UGR-endpoint`, or existence of `A_true`.

The adjacent trusted modules now close two statements that were previously
only analytic guidance:

- `RadialTwistCausticLaw.lean` proves every squared-radius level set—and hence
  the explicit first caustic circle—is null under the exact standard Gaussian
  probability law. It also proves the exact radial tail probability and
  actual core-tail probability little-o law. This does not restore a global
  inverse.
- `CausticGaussianTail.lean` proves
  `exp(-π/(2κ)) = o(κ^N)` as `κ→0+` for every natural `N`.
- `RadialTwistCoreBounds.lean` proves the angle and radial-derivative scalar
  budget `≤5α` on `r²≤4+α/|κ|` under `4|κ|≤α`; converting this to a uniform
  Jacobian/operator-norm and core-inverse theorem was the next LC2 gate.
- `RadialTwistCoreJacobian.lean` proves the actual interpolation derivative,
  exact determinant formula, and positive determinant on the core.
  `RadialTwistCoreInjectivity.lean` then proves the product-norm bound
  `||D(Tκ-Id)||≤18α` and global core injectivity for `α<1/18`. Controlled
  inversion is closed in `RadialTwistCoreInverse.lean` only on the exact core
  image, with inverse Lipschitz constant `(1-18α)⁻¹` and composition
  stability. `RadialTwistCorePosteriorGate.lean` proves the restricted
  change-of-variables and positive inverse-Jacobian denominator bounds. The
  full Gaussian posterior and OU heat quotient remain open because
  outside-core overlap, convolution, and numerator regularity are not yet
  controlled.
- `ConditionalExpectationTailContraction.lean` proves the generic Banach and
  Hilbert `L²` conditional tail-contraction atom needed by LC3. It does not
  provide spatial derivatives or endpoint-flow stability.
- `RadialTwistTailVelocity.lean` proves the radial specialization for both the
  unscaled tail displacement and the genuinely normalized radial secant,
  including raw and conditional all-orders `L²` decay. It proves the exact
  third weighted Gaussian tail moment and closes the strong `L²` error to the
  matching truncated radial infinitesimal field. This is not an identification
  with the nonlinear rectification velocity.
- `PlanarEnergyNormBridge.lean` records that Mathlib's default norm on
  `ℝ×ℝ` is the product max norm and proves
  `‖z‖²≤radiusSquared(z)≤2‖z‖²`. Exact constants in this note refer to the
  Euclidean scalar energy `radiusSquared`, not to an unproved product-`Lp`
  isometry.
