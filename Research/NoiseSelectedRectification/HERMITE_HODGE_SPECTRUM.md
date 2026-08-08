# Hermite-Hodge Spectrum of the Candidate OU Generator

Status: analytic derivation with a formally certified scalar layer. It is not
yet a theorem about the full rectification operator.

## Setup

Linearize at the identity transport. Let `u` be a smooth vector field in the
homogeneous degree-`n` Gaussian Hermite chaos, satisfying the two tangency
identities

```text
div u = 0,                 x dot u(x) = 0.
```

The radial-twist modes provide nonlinear measure-preserving curves with these
infinitesimal fields. Put

```text
a_t = t + (1-t)r,
b_t = (1-t)s,
q_t = a_t^2+b_t^2,
r^2+s^2=1.
```

At the identity, `Z_t=a_t X+b_t W`. Mehler's formula gives

```text
E[u(X) | Z_t=z] = rho_t^n u(z/sqrt(q_t)),
rho_t = a_t/sqrt(q_t).
```

Differentiating both the conditional numerator and denominator, using
Gaussian integration by parts, and propagating the velocity variation through
the base endpoint ODE gives the candidate finite-noise multiplier

```text
K_(r,n) = r integral_0^1 a_t^(n-1) / q_t^((n+1)/2) dt.
```

For `n=1`, this is exactly
`r arccos(r)/sqrt(1-r^2)`, matching
`GaussianLinearSkewMultiplier.lean`.

## Slow-noise spectrum

Set `r=sqrt(1-c)` and `s=sqrt(c)`. Uniformly for `t in [0,1]`,

```text
d/dc log[integrand] at c=0
  = -1/2 -(n-1)(1-t)/2 +(n+1)(1-t)t/2.
```

Its integral is `-(n+1)/6`. Therefore the predicted generator is

```text
A'(Id)u = -lambda_n u,       lambda_n=(n+1)/6.
```

`HermiteHodgeSpectrum.lean` proves the integral identity, positivity, strict
increase in `n`, and the exact normalizations `lambda_1=1/3` and
`lambda_3=2/3`, without `sorry` or project axioms.

`HermiteFiniteNoiseOrdering.lean` additionally proves the exact finite-refresh
ordering `K_(r,2k+3) < K_(r,2k+1)`.  The proof uses the pointwise factor
`(a_t^2/q_t)^k in (0,1)` and then a strict integral inequality, so the
high-band preference is not an artifact of the `c -> 0` Taylor expansion.

The boundary-coordinate calculation in
`HermiteFiniteNoiseBoundaryLayer.lean` reveals a crucial qualification. At
fixed finite refresh, the degree-`2k+1` multiplier is a truncated Student/Beta
integral and decays only as `k^(-1/2)`. The coupled limit `kc -> lambda`
interpolates between this boundary layer and the Hodge heat generator; see
`FINITE_NOISE_BOUNDARY_LAYER.md`.

This spectrum is not itself new. Shigekawa's classical Weitzenbock identity on
Gaussian/Wiener space is

```text
Delta_q = L + q Id.
```

Consequently `Delta_1` has eigenvalue `n+1` on degree-`n` one-forms, and the
candidate linearized rectification generator is exactly `-Delta_1/6` on the
coexact/tangent sector. Yang's Fock-space treatment also gives the classical
exact/coexact decomposition and absence of harmonic one-forms. The only
potentially independent statement here is the analytic identification of the
rectification derivative with this already-known Hodge heat generator.

At the certified scalar level, the candidate continuous orbit has mode
amplitude

```text
E_n(tau)^(1/2) / E_n(0)^(1/2) = exp(-(n+1) tau / 6).
```

`HermiteHodgeSpectrum.lean` proves positivity, strict ordering of higher modes,
and convergence to zero under unbounded accumulated slow time. Thus, after the
analytic bridge is closed, the local selection semigroup is not merely
analogous to a Hodge heat flow: it is `exp(-tau Delta_1/6)` on the coexact
sector.

`SpectralViscosityBudget.lean` proves the exact inverse law
`tau_n(E,delta)=log(E/delta)/lambda_n`, proves that any larger budget meets the
same target, and proves that higher modes need strictly less accumulated time
for a fixed error ratio. This is a theorem-derived control quantity, not yet a
runtime policy.

## Independent numerical falsification

The nonlinear family

```text
T_epsilon(x) = rotation_(epsilon (|x|^2-4)) x
```

has pure third-Hermite infinitesimal field in dimension two. Automatic
differentiation of the candidate nonlinear generator at 30 fixed Gaussian
points gave regression multipliers

```text
epsilon=0.0020: -0.6666489, relative residual 0.00794
epsilon=0.0010: -0.6666622, relative residual 0.00397
epsilon=0.0005: -0.6666656, relative residual 0.00198.
```

The residual halves with `epsilon`, consistent with the predicted limit
`-2/3`. The same implementation reproduces the exact planar rotation
generator to `6e-16`. These computations select the conjecture but are not
proof evidence.

## Promotion obligations

1. Prove the conditional-density derivative with an `L²(gamma)` remainder
   uniform in `t`, including the endpoint `t=1`.
2. Prove the Mehler/Hermite identity for vector fields and the weighted Hodge
   tangency relation on a closed domain.
3. Justify differentiating the nonautonomous endpoint ODE and obtain the stated
   multiplier, not merely its formal series.
4. Extend from finite chaos expansions to the graph norm of the number
   operator and identify the generator as a self-adjoint spectral multiplier.
5. Compare that operator with the pressure projection in AHT and with known
   Witten/Ornstein-Uhlenbeck Hodge Laplacians before claiming novelty.

## FlowA transfer corollary under test

The existing production controller chooses restart memory using bounded
heuristics of metric deltas, while `spectral_budget.py` only checks a planar
angle inequality. The theorem would support a qualitatively different policy:

1. estimate degree-banded coexact residual energies `E_n` from Gaussian source
   samples and endpoint residuals;
2. reject the estimate when its weighted-divergence defect exceeds a stated
   tolerance;
3. choose accumulated viscosity from the exact predicted contraction
   `exp(-(n+1)tau/6)` needed by unresolved bands;
4. freeze only bands/channels whose protected error is already below target,
   while keeping them readable by clocks and cross-attention;
5. translate the result through the existing noise-bias, adaptive-reflow, and
   channel-freeze mechanism adapters rather than duplicating policy in the
   FlowA mainline.

This controller stays disabled until the rectification/Hodge identification is
proved. Its practical acceptance test is a locked multi-pocket, multi-seed
comparison against the current heuristic schedule with raw and assisted
metrics separated.

If these obligations close, this supplies a concrete bridge between Brenier
polar geometry, weighted Hodge decomposition, and OU spectral calculus. The
Hodge spectrum and decomposition remain cited inputs, not contributions. If a
prior theorem already identifies the same rectification derivative on the same
map fibre, the claim must be reclassified rather than renamed.
