# Genuine Radial Posterior Branch Gate

`RadialPosteriorBranchGate.lean` replaces the abstract branch locations used
in `MultibranchLikelihoodAmplification.lean` by two source points from the
actual radial-twist model. Assume `kappa>0`, take the midpoint observation
`z=0`, and compare:

- the core source `x_core=0`, whose contracted centre is exactly zero;
- the outside caustic source
  `x_out=positiveCausticPointX(kappa)`, with
  `|x_out|^2=4+pi/kappa` and `F_(1/2)(x_out)=0`.

For `0<c<1`, Lean proves

```text
|G_(c,1/2)(x_out)|^2
  = (sqrt(1-c)-1)^2 (4+pi/kappa)/4,

K_out/K_core
  = exp(-c(4+pi/kappa)/(2(1+sqrt(1-c))^2)) -> 1
```

as `c→0+`. Thus the genuine radial Gaussian likelihood gate does **not**
suppress this fixed outside caustic branch in the interior small-noise limit.
The effect is geometric: centre displacement is order `c`, while its squared
value divided by variance `c/4` is again only order `c`.

This is not yet a theorem that the outside posterior *mass* stays positive.
The displayed branch is a point of zero Gaussian mass. The existing overlap
theorem supplies a positive-mass neighborhood at `c=0`, but a complete
positive-noise conclusion still needs a uniform local chart/Laplace estimate
for that neighborhood and the corresponding branch velocities.

The terminal regime remains separate. Lean proves

```text
G_(c,1)(x)=G_(c,1)(y) iff x=y,
```

and distinct fixed branches have positive squared target separation because
`T_kappa` is bijective. This validates fixed-branch off-diagonal suppression
near `t=1`, but does not by itself dominate an unbounded continuum of outside
sources. Such a theorem must assume or prove uniform target separation on the
chosen complement plus a tail/tightness estimate.

## Prior-art boundary

Gaussian-kernel cancellation, rationalization of the square-root contraction,
and local multibranch/Laplace behavior at a caustic are standard analytic
mechanisms. The contribution here is a machine-checked realization in the
specific nonlinear radial witness and a clean separation of the interior
caustic from the terminal unique-root layer. No novelty claim is made for a
general posterior asymptotic theorem, which is still open.
