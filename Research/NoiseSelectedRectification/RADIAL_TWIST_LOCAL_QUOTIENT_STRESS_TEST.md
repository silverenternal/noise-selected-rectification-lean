# Radial-Twist Local Quotient Stress Test

Status: independent handwritten stress test. This note does not promote a
Lean theorem and does not modify the proof plan.

## Question under test

Fix `c>0`, put `s=sqrt(1-c)` and `epsilon=1-t`, and write

```text
T0       = T(x0),
z_e      = G_(c,1-epsilon)(x0),
b        = T0 - s x0,
D_e T(xi)= (T(x0+epsilon xi)-T0)/epsilon.
```

The candidate fixed-centre terminal velocity is `b`.  The exact rescaling,
before any Taylor expansion, is

```text
(G(x0+epsilon xi)-z_e)/epsilon
  = (1-epsilon) D_e T(xi) + epsilon s xi,                 (1)

(T(x0+epsilon xi)-z_e)/epsilon
  = b + D_e T(xi).                                       (2)
```

After `dx=epsilon^2 dxi` cancels the two-dimensional kernel height, the
quotient over a rescaled window `W_e` is therefore

```text
 integral_W k_c(H_e(xi)) rho(x0+epsilon xi)
             [b + D_e T(xi)] dxi
 --------------------------------------------------- ,    (3)
 integral_W k_c(H_e(xi)) rho(x0+epsilon xi) dxi
```

where `H_e` is the right side of (1) and
`k_c(u)=(2 pi c)^-1 exp(-|u|^2/(2c))`.

## Heuristic supported by the exact algebra

Assume `T` is differentiable at `x0`, `A=DT(x0)`, and the source density is
continuous and positive at `x0`.  On every fixed bounded window,

```text
D_e T(xi) -> A xi,
H_e(xi)   -> A xi,
rho(x0+epsilon xi) -> rho(x0).
```

If the window is centrally symmetric, `k_c(A xi)` is even and `A xi` is odd.
Consequently the leading nonconstant numerator integrates to zero and (3)
formally tends to `b`.  This part does not require `det A=1`; on a fixed
bounded window it does not even require `A` to be invertible.

For the full-plane limit, invertibility is important.  If `A` is invertible,

```text
(2 pi c)^-1 integral exp(-|A xi|^2/(2c)) dxi = 1/|det A|.
```

The same constant multiplies `b` in the numerator and cancels in the
quotient.  For the actual affine radial twist `det DT(x0)=1`, but the
cancellation—not the value one—is what protects the zeroth-order candidate.

This is a **heuristic derivation**, not a proved quotient limit in the current
Lean tree.

## Source-density and nonlinear-Jacobian stress test

For the standard Gaussian source,

```text
rho(x0+epsilon xi)
  = rho(x0) [1 - epsilon <x0,xi> + O(epsilon^2 |xi|^2)].
```

If `T` is `C2`, then

```text
D_e T(xi) = A xi + (epsilon/2) D2T(x0)[xi,xi] + o(epsilon).
```

Thus the density gradient and the curvature of `T` generally produce a
nonzero **first-order correction** to the quotient.  They do not produce an
extra zeroth-order drift under dominated convergence and symmetric
localization.  A change to target-centre coordinates introduces
`|det DH_e|^-1`; its leading constant `|det A|^-1` cancels, while its variation
again contributes at first order.  Therefore:

- `T0-s x0` is a plausible terminal value;
- it is not, without further calculation, the first-order expansion in
  `epsilon`;
- omitting the source-density gradient or Jacobian variation would be fatal
  for any claimed rate or generator correction.

Working in source coordinates, as the current posterior integrals do, avoids
needing a Jacobian in (3).  It does not remove the domination obligations.

## Minimal counterexamples to overbroad formulations

### Nonsymmetric finite window

Take the two-dimensional identity map, `x0=0`, and the fixed rescaled window

```text
W = [0,R] x [-R,R].
```

Then `b=0`, but the limiting first component of (3) is

```text
 integral_0^R xi exp(-xi^2/(2c)) dxi
 ------------------------------------  > 0.
 integral_0^R    exp(-xi^2/(2c)) dxi
```

Hence “every finite local window has limit `b`” is false.  Central symmetry,
or an asymptotically balanced exhaustion, is essential.  The current
`xiBox R=[-R,R]^2` passes this test.

### Boundary rather than strict interior

Even with a symmetric ambient box, intersecting at a core boundary produces
a half-space in rescaled coordinates.  The same identity-map calculation
gives a nonzero truncated-Gaussian mean.  A strict interior margin is not a
technical convenience; it prevents a leading boundary bias.

### Singular derivative

For a local model such as `T(x1,x2)=(x1^3,x2)` at the origin, `DT(0)` is
singular and the concentrating scales are `epsilon^(1/3)` and `epsilon`, not
`epsilon` in both coordinates.  The `epsilon^2` rescaling and full-plane
Gaussian normalization above fail.  This does not refute the radial-twist
case, whose derivative is invertible, but it refutes a theorem stated for
arbitrary differentiable maps.

### Discontinuous source density or multiple terminal roots

A density with unequal one-sided limits gives a nonzero weighted mean even on
a symmetric window.  Likewise a noninjective terminal map can retain several
roots with different branch drifts.  The smooth positive Gaussian density and
bijective radial twist exclude these examples; a general Flow Theory theorem
must state the corresponding hypotheses.

## Fixed, finite, and expanding windows are different claims

For a fixed symmetric `R`, the ratio

```text
local numerator / local denominator
```

has the candidate limit under bounded dominated convergence.  However,
`localCoreContributionVelocity` in the current Lean code divides the local
numerator by the **full core denominator**.  At fixed `R` its limit contains
the local posterior-mass fraction and is not automatically `b`.

An expanding window can remove that fraction only after proving all of the
following:

1. `R_e -> infinity` and `epsilon R_e -> 0`;
2. the rescaled core exhausts the whole plane in posterior mass;
3. Taylor remainders are uniformly integrable on the growing window;
4. the denominator outside the window is negligible relative to the full
   denominator;
5. the **centred** numerator outside the window is negligible.

The existing two-scale and annulus files prove strong tail statements, but a
raw nonlocal-numerator estimate alone is not logically identical to items 4
and 5.  For identifying `b`, the stable target statement is

```text
  || N_core(epsilon) - b D_core(epsilon) || / D_core(epsilon) -> 0,   (4)
```

not merely `N_nonlocal/D_core -> 0`.  Decomposing (4) preserves the exact odd
cancellation in the local chart and makes the missing denominator-mass term
visible.

## Precise hypotheses for a defensible positive theorem

A fixed-centre radial quotient theorem should explicitly require:

- fixed `c>0` while `t->1-`;
- `T` is `C1` near `x0`, with invertible `DT(x0)` and a quantitative local
  lower singular-value bound; `C2` or a named derivative modulus is needed
  for a rate;
- the source has a continuous positive density at `x0` and sufficient moments
  for the nonlocal Bochner bound;
- `x0` has a strict core-interior margin;
- the rescaled windows are centrally symmetric or asymptotically exhaust the
  full limiting Gaussian law;
- core-annulus and outside-branch denominator fractions vanish;
- the centred numerator in (4) is uniformly integrable;
- the observation remains `T(x0)+O(epsilon)`.  A reached characteristic not
  satisfying this scale cannot reuse the fixed-centre theorem;
- the full denominator stays positive and finite.

Under these hypotheses the density gradient, nonlinear Jacobian, and Hessian
terms affect the first correction but not the candidate terminal value.

## Status ledger

- **Proven in Lean elsewhere:** exact identities defining `G`, the response,
  fixed-parameter integrability, local scale cancellation, strict core margin,
  core-annulus bounds, and global outside separation/numerator suppression.
- **Handwritten heuristic here:** the rescaled local quotient tends to
  `T(x0)-s x0` by oddness.
- **Counterexamples here:** nonsymmetric windows, boundary localization,
  singular derivatives, discontinuous densities, and multiple terminal roots
  invalidate broader formulations.
- **Required lemma:** prove the centred quotient estimate (4), including the
  nonlocal denominator fraction, first at the contracted centre and only then
  along reached characteristics.

## Tao/PFR workflow check

The discipline remains explicit in `BLUEPRINT.md` under “Tao-style execution
discipline”: atomic statements, separate exploration/handwritten/Lean/prior
statuses, counterexamples before generalization, and no hidden analytic
axioms.  Both `todo.json` files preserve the same rules through
`falsification`, `atomic_ownership`, `backtracking_rule`, four-state promotion,
and removed-hypothesis counterexample gates.  The JSON plans encode the
discipline semantically rather than repeating the literal “Tao/PFR” label.
