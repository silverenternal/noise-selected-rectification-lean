# Local Core Posterior Lower Bound

`RadialTwistLocalCorePosterior.lean` closes the local denominator side of the
terminal boundary-layer calculation for the actual radial witness.

For a reference source point with strict radial-core margin, it proves that
the translated box

```text
x0 + (1-t) [-R,R]^2
```

lies entirely in the core under an explicit safe-radius condition. Its
standard-Gaussian mass is bounded below by a positive constant times
`(1-t)^2`. The contracted OU centre is Lipschitz on that box, giving a
matching posterior-kernel lower bound.

Most importantly, Lean proves the exact scale cancellation

```text
kernel_height * (1-t)^2
  = (2*pi*c)^(-1) exp(-A(alpha,c,t)^2 R^2 / c),
```

and therefore a nonsingular lower bound for the concrete core posterior
denominator. The power of `(1-t)` is not hidden inside an unnamed constant.
The remaining scalar factor is also proved to converge to an explicit
strictly positive terminal value, and hence is eventually bounded below by
half that value.

This does not finish the velocity limit. The remaining analytic work is to
control the complete outside denominator/numerator uniformly and to integrate
the local numerator cancellation into the quotient. The midpoint caustic is a
different regime and cannot use this terminal separation argument.
