# Nonlinear Brenier Stationarity: Falsification Calculation

Status: analytic derivation in progress.  The numerical checks below are
conjecture-selection evidence only and are not theorem evidence.

## Small-noise expansion

Let `T` be a smooth diffeomorphism, `F_t=(1-t)Id+tT`, and `alpha=1-t`.
Under physical OU variance `c`, the interpolation variable can be written

```text
Z_t^c = G_t^c(X) + alpha sqrt(c) W,
G_t^c(x) = F_t(x) - alpha c x/2 + O(c^2).
```

Let `B_t=DF_t`, `A_t=B_t^{-1}`, and let `q_t` be the density of
`F_t(X)`.  Applying the heat-kernel quotient expansion to the posterior mean
in

```text
v_t^{c,T}(z) = (E[T(X) | Z_t^c=z]-z)/alpha
```

gives the candidate velocity derivative, evaluated at `z=F_t(x)`,

```text
w_t(F_t(x)) = 1/2 DT A_t x
  + alpha/2 [Delta_s h_t + 2 grad_s(log q_t) . grad_s h_t](F_t(x)),
h_t = T o F_t^{-1}.
```

The base endpoint variation therefore has the candidate formula

```text
A(T)(x) = integral_0^1 DT(x) A_t(x) w_t(F_t(x)) dt.
```

Promotion requires a uniform heat-kernel remainder, differentiation of the
endpoint ODE, and an integrable domination bound.  None is inferred from this
formal expansion.

## Falsification checks

The formula was evaluated by automatic differentiation and high-order
Gauss--Legendre integration for

```text
T_epsilon = grad( |x|^2/2 + epsilon cos(x_1) cos(x_2) ),
epsilon in {0.01, 0.02, 0.05, 0.1}.
```

For `epsilon<1/2` the potential is uniformly convex because the perturbing
Hessian has uniformly bounded operator norm.  Three nonsymmetric points were
tested.  The integrand was visibly nonzero at intermediate times, while the
terminal integral was between `10^-18` and `10^-16`; division by `epsilon^2`
did not reveal a stable residual.  The identity and linear cases also returned
zero.

Interpretation: this test did not find the sought counterexample.  It instead
suggests an exact cancellation for convex-gradient `T`, plausibly because the
endpoint first variation is simultaneously tangent to the fixed-pushforward
fibre and orthogonal to it in a weighted Hodge metric.

## Proof target produced by the calculation

The next lemma is deliberately stronger and cleaner than the numerical test:

> **Gradient stationarity identity.** For a uniformly convex `C^4` potential
> with controlled derivatives, the displayed integrand is an exact time
> derivative whose boundary contribution vanishes; equivalently `A(T)=0` for
> `T=grad Phi`.

The proof must identify the primitive intrinsically or prove the two
orthogonality statements:

1. marginal preservation places `A(T) o T^{-1}` in the
   `nu`-weighted divergence-free tangent space;
2. differentiation of the rectification endpoint places the same vector in
   the complementary gradient closure.

Their intersection is zero by integration by parts under the coercive density
and decay assumptions.  Establishing both inclusions with remainders would
unify Brenier polar factorization with weighted Hodge theory; the OU semigroup
supplies the concrete selection metric on the complementary modes.

The abstract closure is now formalized in
`WeightedHodgeStationarity.lean`. Differentiating any locally constant smooth
constraint annihilates the curve velocity, and membership in a subspace
together with orthogonality to it forces exact zero. This does not close the
nonlinear theorem: one must still instantiate expectation observables in
weighted `L²`, justify differentiation under the integral, and prove that the
endpoint variation belongs to the closed target-gradient subspace. Keeping
these obligations separate prevents the conclusion from being hidden in a
single assumption.

## Immediate adversarial tests

- Repeat the derivation for a smooth non-gradient transport to recover strict
  planar/skew dissipation rather than zero.
- Test a convex-gradient map whose Hessians at different points do not commute.
- Find the exact time primitive; if none exists, search for a pointwise curl in
  the terminal variation at higher perturbation order.
- Check boundary terms for noncompact Gaussian support rather than discarding
  them formally.
- Compare the resulting pressure/Poisson equation with AHT and the
  fibered-Wasserstein entropic relaxation before asserting novelty.
