# Radial-Twist Weak Continuity Equation

Status: explicit-flow theorem, Lean complete for the test class below.

## Test functions

Let (E=\mathbb R^2) with the product norm used by the Lean model, and let
(\gamma) be `standardGaussianMeasure`.  The formal test class
`WeakC1Test` is

\[
\phi:E\to\mathbb R,\qquad
\phi\in C^1,\qquad
\|\phi\|_\infty<\infty,\qquad
|\phi(x)-\phi(y)|\le L\|x-y\|.
\]

This is a concrete bounded (C^1\)-Lipschitz class.  Every compactly
supported (C^1) function on finite-dimensional (E) belongs to this class:
compactness bounds the function and derivative, and the derivative bound
gives a global Lipschitz constant.  That standard inclusion is not used as an
implicit Lean axiom; callers currently provide the bounds when constructing a
`WeakC1Test`.

## Explicit law and velocity

For the already certified radial flow (X_t(x)=\operatorname{flow}(\kappa,t,x)),
define

\[
\mu_t=(X_t)_\#\gamma,
\qquad
b_\kappa(x)=\operatorname{velocity}(\kappa,x).
\]

Measure preservation gives the exact law identity (\mu_t=\gamma).  Along
every trajectory, the ordinary chain rule gives

\[
\frac{d}{dt}\phi(X_t(x))
=D\phi(X_t(x))[b_\kappa(X_t(x))].
\]

This is formalized pointwise; no inverse branch or conditional density is
introduced.

## Differentiation under the integral

For (h\ne0), the test secant satisfies

\[
\left|\frac{\phi(X_{t+h}(x))-\phi(X_t(x))}{h}\right|
\le 2L\,\|b_\kappa(X_t(x))\|.
\]

The right side is integrable because the velocity is in
(L^2(\gamma)), (\gamma) is a probability measure, and (X_t) preserves
(\gamma).  Dominated convergence therefore proves

\[
\frac{d}{dt}\int_E\phi(X_t(x))\,d\gamma(x)
=\int_E D\phi(X_t(x))[b_\kappa(X_t(x))],d\gamma(x)=0.
\]

Equivalently, since (\mu_t=\gamma),

\[
\frac{d}{dt}\int_E\phi,d\mu_t
=\int_E D\phi(y)[b_\kappa(y)],d\mu_t(y)=0.
\]

The Lean proof includes the marginal-law equality, trajectory chain rule,
dominating estimate, integrability gate, dominated-convergence passage, and
both Lagrangian and Eulerian forms of this weak identity.

## Exact boundary

This result is an inhabited LC4 atom for the **explicit radial-twist flow**.
It does not prove any of the following:

- that an OU-rectification endpoint equals this flow;
- existence or uniqueness for a conditional-expectation velocity field;
- a superposition principle for a general weak law curve;
- compressibility or uniqueness of a regular Lagrangian flow;
- promotion of a weak endpoint derivative to an (L^2(\gamma)) map
  derivative.

The next LC4 boundary is to repeat the test-function argument for the
caustic-safe conditional-law velocity, where measure preservation and the
explicit global secant domination are no longer available for free.  LC5
still requires an independent RLF uniqueness/compressibility theorem.
