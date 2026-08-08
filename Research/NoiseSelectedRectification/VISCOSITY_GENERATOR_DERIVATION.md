# OU-Rectification Generator: Exact Definition and First Tests

## Exact update operator

Let `X,W ~ gamma_d` be independent, `Y=T(X)`, `r_c=sqrt(1-c)`, and
`s_c=sqrt(c)`.  Set

```text
U_c = r_c X + s_c W,
Z_t^c = (1-t) U_c + tY.
```

Whenever a regular conditional law exists, the ordinary rectification velocity
is

```text
v_t^{c,T}(z) = E[Y-U_c | Z_t^c=z]
             = (E[Y | Z_t^c=z]-z)/(1-t),       t<1.
```

Assume this field has a unique regular Lagrangian/ODE flow
`Phi_{s,t}^{c,T}` and that its terminal limit exists.  The exact operator is

```text
V_c(T)(u) = Phi_{0,1}^{c,T}(u).
```

Because `U_c ~ gamma_d` and rectification preserves both marginals,
`V_c(T)_# gamma_d=nu`.  This statement deliberately separates operator
definition from the much stronger differentiability assertion

```text
A(T) = lim_{c downarrow 0} (V_c(T)-T)/c.
```

The latter still needs a named map class, topology, endpoint regularity, and a
uniform remainder estimate.

## Exact positive cases

### One dimension

If the rectification ODE is uniquely solvable with an order-preserving endpoint
flow, `V_c(T)` is increasing.  It pushes `gamma_1` to `nu`, so uniqueness of
the monotone rearrangement gives

```text
V_c(T) = F_nu^{-1} o F_gamma
```

for every admissible input coupling, not only for the Brenier input.  Thus the
one-dimensional case is an exact one-step projection.  The remaining proof
obligations are the precise ODE order theorem and quantile uniqueness under the
chosen regularity assumptions.

### Commuting Gaussian case

For `nu=N(0,Sigma)` and `T_B=Sigma^(1/2)`, the refreshed pair has

```text
Cov(U_c)=I,  Cov(Y)=Sigma,  Cov(U_c,Y)=r_c Sigma^(1/2).
```

All matrices diagonalize in the eigenbasis of `Sigma`.  Each coordinate is a
scalar Gaussian rectification whose endpoint scale is positive and must equal
the target standard deviation.  Hence `V_c(T_B)=T_B` for every admissible
`c`.  This is an exact stationarity test, not yet a nonlinear theorem.

The same argument suggests exact fixedness for product-coordinate monotone
maps and for rotationally equivariant radial transports, provided the
rectification flow preserves the corresponding symmetry and orientation.

## Planar normalization theorem

On the standard-Gaussian planar rotation orbit, exact rectification changes the
angle by `theta -> phi_(sqrt(1-c))(theta)`.  Direct differentiation gives

```text
d/dc phi_(sqrt(1-c))(theta)|_(c=0)
  = -(theta-sin(theta)cos(theta))/(2 sin(theta)^2)
  = -kappa(theta).
```

For `0<theta<pi`, `kappa(theta)>0`.  If
`J(theta)=2(1-cos(theta))`, then the proposed slow-time flow satisfies

```text
dJ/dtau = -2 sin(theta) kappa(theta) < 0.
```

These statements are proved in `GaussianViscosityGenerator.lean`.  Any general
formula for `A` that does not reduce to this rate is false.

## The first genuinely nonlinear test

Symmetric examples cannot decide the conjecture.  The next fatal calculation
must use a coupled Brenier map

```text
T_epsilon = grad( |x|^2/2 + epsilon f(x) )
```

with a smooth bounded-Hessian, nonseparable `f`, chosen so the potential stays
uniformly convex.  One must differentiate the conditional expectation and the
endpoint ODE jointly, with a controlled `o(c)` remainder.  There are only three
acceptable outcomes:

1. `A(T_epsilon)=0`: evidence for exact/asymptotic Brenier stationarity;
2. `A(T_epsilon) != 0` but the drift is higher order in `epsilon`: replace the
   claim by the correct local normal form;
3. a first-order nonzero drift: the present global selection conjecture is
   refuted and must be replaced, not rescued by ad hoc assumptions.

## Weighted-Hodge hypothesis

Near the identity, a perturbation `u` changes the Gaussian density through its
Gaussian-weighted divergence.  The tangent space therefore splits formally
into a gradient component and a weighted divergence-free rearrangement
component.  The current local hypothesis is that the derivative of `V_c`
preserves the gradient component and damps the rearrangement component by a
positive operator determined by the OU/conditional-expectation response.

This would connect three structures—Brenier polar factorization, weighted
Hodge decomposition, and OU spectral calculus—but it remains a conjecture
until the operator and its remainder bounds are proved.  The planar rotation
is only its lowest-dimensional divergence-free normalization.

### First Hermite layer

There is an exact formal calculation on linear perturbations.  Write
`T_epsilon(x)=x+epsilon Hx` and decompose `H=S+K` into symmetric and
skew-symmetric parts.  Put

```text
a_t = t+(1-t)r,  b_t=(1-t)s,  q_t=a_t^2+b_t^2,
n_t=(1-r)a_t-s b_t,  h_t=n_t/q_t,
lambda_t=(1-r)-n_t a_t/q_t,
```

where `r^2+s^2=1`.  Differentiating the Gaussian conditional numerator and
denominator at `epsilon=0` gives the linearized velocity

```text
L_t(H) = ((1-t h_t)a_t/q_t) H + (t lambda_t/q_t) H^T.
```

The base flow has scale `sqrt(q_t)`, so variation of constants yields endpoint
derivative `K_c(H)=integral_0^1 L_t(H)dt`.  Direct integration separates the
two invariant subspaces:

```text
K_c(S)=S,
K_c(K)=q(r) K,
q(r)=r arccos(r)/sqrt(1-r^2).
```

For `0<r<1`, `0<q(r)<1`; the strict inequality is formally proved in
`GaussianLinearSkewMultiplier.lean`.  The derivation of `L_t` and its integral
still needs a rigorous conditional-density differentiation theorem and a
uniform endpoint-ODE remainder before `K_c` can be promoted as a theorem about
`V_c`.  In slow physical-noise time, `q(sqrt(1-c))=1-c/3+o(c)`, predicting
generator `0` on symmetric modes and `-K/3` on skew modes.

## Existing-flow identity test

The AHT/vertical polar flow already descends quadratic cost on a fixed
pushforward fibre.  On a planar orthogonal orbit with the ambient Frobenius
metric, its angular rate is proportional to `-sin(theta)`, whereas the exact
OU-rectification rate is `-kappa(theta)`.  The rates are not related by a
constant time rescaling.  However, on this one-dimensional orbit define

```text
g_OU(theta) = 2 sin(theta) / kappa(theta).
```

For `0<theta<pi`, this weight is positive and
`g_OU(theta) kappa(theta)=dJ/dtheta`.  Thus the OU angular flow is exactly the
gradient flow of the same cost for a state-dependent metric.  Both facts are
proved in `GaussianViscosityGenerator.lean`.  This is a negative novelty
result: a one-dimensional strict descent can always be represented this way,
so only a high-dimensional intrinsic metric/operator identity can distinguish
the theory from preconditioned AHT.
