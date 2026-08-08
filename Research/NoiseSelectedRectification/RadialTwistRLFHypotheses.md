# Deterministic-flow / RLF decision for the radial posterior quotient

## Exact decision

For fixed `0 < refresh < 1` and `0 ≤ t ≤ T < 1`, the explicit full-branch
posterior quotient has a pointwise classical characteristic through every
initial point.  That is a theorem about the **formula**.  It is not yet a
regular Lagrangian flow (RLF) theorem for the conditional barycentric field:
M1/M2 now calibrate a jointly Borel preterminal representative, and M3 has a
fixed-positive-refresh preterminal dynamic-plan boundary.  The global
Gaussian-Sobolev, divergence, and density requirements below have still not
been instantiated for that same field.

Accordingly, M5 is **blocked, not refuted**.  The first paper must use neither
“deterministic RLF” nor a deterministic endpoint map until every unchecked
cell in the table is discharged for the same calibrated field.

## Chosen theorem and reference measure

The only selected upgrade theorem is Ambrosio--Figalli, *On Flows Associated
to Sobolev Vector Fields in Wiener Spaces*, Theorem 1.2
([arXiv:0803.1359](https://arxiv.org/abs/0803.1359), pp. 2--3).  In the present
two-dimensional setting use the fixed standard Gaussian reference measure
`gamma`; `Z_(refresh,0)` has that law.  This is preferable to silently using
the moving observation law as a reference measure.

For `p,q>1`, their theorem requires a Borel field `b` such that, on the
chosen horizon,

```text
|b_t| in L^1_t L^p(gamma),
b_t in LD^q(gamma),  sym grad b in L^1_t L^q(gamma),
div_gamma b in L^1_t L^q(gamma),
exp(lambda [div_gamma b]_- ) in L^infinity_t L^1(gamma)
```

for an exponent `lambda >= r T`, where `r=max(p',q')`.  The conclusion is a
unique `L^r`-regular flow: its pushed-forward density is uniformly bounded in
`L^r(gamma)`.  It is **not** automatically an `L^infinity`-compression
statement.  Definition 1.1 also requires the a.e. Bochner integral equation.

## Exact hypothesis table

| Ambrosio--Figalli item | Exact radial-quotient evidence | M5 status |
| --- | --- | --- |
| Borel field | `RadialTwistPosteriorVelocityParameterContinuity.lean` gives joint continuity for positive refresh and `t<1`; M1/M2 identify the calibrated Borel representative through the fixed-time pairing route. | Closed for the preterminal representative; an RLF would still have to use this representative consistently with its `gamma`-a.e. class. |
| `L^1_t L^p(gamma)` velocity | `RadialTwistCM4UniformConditionalMoment.lean` plus `RadialTwistPosteriorVelocityGrowth.lean` gives a global affine-in-`|z|` bound on every fixed `(refresh,T)` cylinder. `RadialTwistRLFFixedNoiseVelocity.lean` gives each-time `L²(gamma)` and `RadialTwistRLFTimeIntegrability.lean` proves actual product-space `L²((dt|[0,T])×gamma)` plus product-Bochner integrability for the same unmodified quotient. | The product-measure integrability gate is closed. A formal Bochner `L¹_t(L²_gamma)` identification remains an interface task, and derivative/divergence/compression rows are still open; this is not yet an Ambrosio--Figalli instantiation. |
| `LD^q` / symmetric weak derivative | `RadialTwistPosteriorFixedRefreshDerivativeLocality.lean` makes `fderiv` Borel, proves an explicit radius-dependent local Gaussian `L∞` (hence `L²`) certificate on every closed ball, and obtains global Gaussian-a.e. differentiability by countable exhaustion. `RadialTwistPosteriorKernelObservationDerivative.lean` independently derives all four pointwise observation-coordinate quotient-rule entries from locally dominated differentiation of the real source numerator and denominator. | Open: no global Gaussian `L^q` derivative majorant or weak-derivative/symmetric-derivative identification. The four pointwise formulae are not a global weak-Sobolev estimate. |
| Gaussian divergence in `L^1_tL^q` | `RadialTwistPosteriorFixedRefreshDerivativeTail.lean` defines the coordinate trace of the actual `fderiv`, proves `|div v|≤2‖Dv‖`, gives local Gaussian `L∞/L²` divergence, and proves the exact implication: global Gaussian `L²` derivative plus the already-proved velocity `L²` gives `div v-z·v ∈ L¹(gamma)`. | Open: the derivative premise, weak-divergence identification, time-integrated exponent, negative-divergence exponential bound, and compression are not proved. |
| exponential negative-divergence integrability | No global bound for `[div_gamma b]_-`, nor its exponential integral, exists. | Open. |
| RLF integral equation and agreement with M3 | M3 externally instantiates the Ambrosio--Gigli--Savaré preterminal dynamic plan for the calibrated field, but no RLF exists yet to compare with it. | Open. |

The compact denominator floor and compact spatial modulus are therefore not
substitutes for the last four rows: both the quotient derivative and its
Gaussian tails must be estimated with the full denominator retained.

## Lean-certified logical non-implication certificate

`RadialTwistRLFHypotheses.lean` proves, without `sorry` or project axioms,
that the smooth scalar field

```text
g(x) = x sin(pi x)
```

has `|g(x)| ≤ |x|`, has every integer as an equilibrium, and satisfies

```text
g'(2n+1) = -(2n+1) pi.
```

Hence `g'` is not bounded below although the field has linear amplitude and
the usual local classical ODE theory applies.  This is a **logical
non-implication certificate only**: the already proved posterior properties
(continuity, local Lipschitzness, fixed-refresh compact-preterminal linear
growth, pointwise characteristics)
cannot by themselves supply global derivative or density control.

It does *not* prove that the radial posterior quotient fails the
Ambrosio--Figalli hypotheses.  In particular, an unbounded pointwise
divergence does not by itself rule out their Gaussian exponential
integrability condition.  No claim about the exact quotient is allowed to use
this generic witness as a replacement for an exact computation.

## Permitted next proof

For the exact calibrated quotient, turn the now-proved product-space
integrability into the theorem's exact Bochner-space formulation if its
chosen statement requires that interface. Then differentiate the complete numerator and denominator under the positive
Gaussian source integral, prove a global Gaussian-weighted majorant on
`[0,T]`, and derive the quotient formula before estimating its symmetric
derivative and Gaussian divergence.  Finally verify the exponential condition
with a displayed exponent `lambda >= rT`; only after that may Theorem 1.2 be
instantiated and compared with the M3 dynamic plan.

Until this is done, the defensible statement is: **a calibrated finite-action
field may admit a superposition solution; deterministic RLF realization is
open.**
