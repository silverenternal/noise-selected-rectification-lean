# P2-G0 calibration: the profile class and the escaping residual

## Purpose

This note checks that the intrinsic fields proposed in
[P2_PHASE_II_ROADMAP.md](P2_PHASE_II_ROADMAP.md) distinguish the already
proved profile theorem from the actual escaping posterior. It is not a
general theorem and does not replace P2-G1--P2-G3.

## Positive calibration: the nonperiodic profile

For

~~~
F_g(x,y) = (y g(x), y(y-1)),
g(x) = (1 + (1/4) tanh x) sin x,
~~~

the zero fibre is the literal union of the sheet

~~~
S = {(s,0) : s in R}
~~~

and the isolated points (z,1) with z in pi Z. At a sheet point, the normal
derivative in the y direction is

~~~
a |-> a (g(s), -1).
~~~

Consequently its normal scale and its normal Gram factor agree:

~~~
sigma_S(s) = J_S(s) = sqrt(1 + g(s)^2).
~~~

The Euclidean sheet has a constant normal reach. More importantly, this
residual has the exact energy identity

~~~
|F_g(s,h)|^2 = h^2 (g(s)^2 + (h-1)^2),
~~~

so the selected sheet tube has a direct global normal lower bound on
|h| <= 1/2; no unproved chart distortion is needed for this realization.

At (z,1), the isolated normal derivative is diagonal in (u,v):

~~~
(u,v) |-> (g'(z) u, v).
~~~

Thus

~~~
J_z = |g'(z)|,
sigma_z = min(|g'(z)|, 1).
~~~

For the displayed nonperiodic g, g'(z) = (1 + (1/4)tanh z) cos z, hence
|g'(z)| >= 3/4 at z in pi Z. The common root radius and the lower coercivity
bound in the Phase-I theorem therefore supply a uniform isolated normal
window. Uniform separation of pi Z gives

~~~
sum_{z in pi Z} exp(-z^2/4) < infinity,
~~~

by packing. Finally, the literal complement has the positive residual gap
proved in the profile theorem. This verifies that the new Phase-II fields
have a nonperiodic positive realization without importing a posterior law or
a precomputed root coefficient series.

This particular residual uses exact identities more efficiently than the
general P2-G1 Taylor/reach package. It is therefore a calibration instance,
not evidence that the general normal-chart derivative theorem is already
proved.

## Negative calibration: the escaping residual

Let

~~~
H(x) = exp(-x^2/2) sin(pi x).
~~~

Its zero set is Z, hence it is uniformly separated. At the root n,

~~~
|H'(n)| = pi exp(-n^2/2).
~~~

For this one-dimensional normal direction,

~~~
sigma_n = J_n = pi exp(-n^2/2).
~~~

The Gaussian-prior weighted complexity term proposed for any q >= 1 already
diverges:

~~~
exp(-n^2/2) sigma_n^(-q)
  = pi^(-q) exp((q-1)n^2/2).
~~~

It is constant at q=1 and grows for q>1, so its sum over integers is
infinite. Hence the failure is named: separated simple roots do not imply a
uniform normal scale or the intrinsic Gaussian complexity needed for
noncompact assembly. This is not merely a failed dominated-convergence proof.
The existing escaping-posterior theorem constructs a noise sequence along
which the genuine normalized Gaussian posterior leaves every compact set.

## Consequence for P2-G0

The proposed intrinsic complexity gate passes a nonperiodic profile with a
selected codimension-one sheet and fails on a smooth, separated, locally
regular residual with actual escape. The next task is not to tune the exponent
or add a chartwise summability premise. It is to prove that the P2-G0 F-side
fields imply the physical allocation and common likelihood envelope required
by P2-G2.

Relevant checked antecedents are the profile and escape modules cited in
P2_PHASE_II_ROADMAP.md, together with the manuscript proof of the exact
energy identities. A Phase-II formal theorem may cite this note only after
the normal-scale and complexity definitions have been encoded without an
atlas field.
