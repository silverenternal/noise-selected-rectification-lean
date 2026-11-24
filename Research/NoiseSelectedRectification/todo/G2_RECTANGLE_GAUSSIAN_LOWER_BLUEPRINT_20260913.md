# Rectangle Gaussian lower integral blueprint

For finite-dimensional real inner-product spaces E, A and T, a fixed
equivalence e:E≃L[A×T], centers a0,t0, radius r>0 and L≥0, derive c>0 with

`integral_(e^-1(closedBall(a0,r)×closedBall(t0,r)))
 exp(-(L norm((e w).fst-a0))^2/(2 epsilon^2)) dw ≥ c epsilon^finrank(A)`

whenever 0<epsilon≤r. Use Haar pushforward through e and the smaller normal
ball of radius epsilon, on which the integrand is at least exp(-L²/2).
The tangent ball and unit normal ball have strictly positive finite volume,
and normal ball volume scales as epsilon^finrank(A). The Haar scalar is
derived and strictly positive. No integral or volume lower bound is input.

Retain L=0 and rank(A)=0. This is the concrete analytic factor for a later
actual inverse-cell evidence lower bound; it does not assume or prove that
the nonlinear residual is controlled by the projected normal coordinate.
