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

It also verifies the deliberately strict first P2 incidence class.  Take the
sheet strip `|h|<1/2` and isolated physical boxes

~~~
|x-z| < rho,   |h-1| < rho,   z in pi Z,
~~~

with the same `rho<=1/4` supplied by the profile geometry.  The sheet strip
is disjoint from every isolated box by the vertical separation, and distinct
isolated boxes are disjoint by the root separation.  Hence the physical
allocation is their literal disjoint union; it is not a least-index repair of
an overlap.  `P2StrictProfileTubeGeometry.lean` formally proves these two
disjointness statements, their common-radius extraction, and measurability of
the physical cells.  This is the active P2 first-theorem incidence route.

The first noncompact assembly consequences are now formalized without a
chosen enumeration.  `P2ProfileRootCountability.lean` derives root
countability from pairwise-disjoint, open nonempty physical tubes, then uses
strict separation/4 intervals and disjoint integral packing to prove the
actual Gaussian root budget

~~~
sum_{z in Z_g} exp(-z^2/4) < infinity.
~~~

`P2ProfileLiteralComplementGap.lean` further proves that the same literal
sheet/root allocation is measurable and that its physical complement has a
strict positive two-dimensional energy gap.  Its half-gap sublevel cover is
the correct near-level nonescape statement for this profile; it is not a
posterior-tail premise.

This particular residual uses exact identities more efficiently than the
general P2-G1 Taylor/reach package. It is therefore a calibration instance,
not evidence that the general normal-chart derivative theorem is already
proved.

## Independent negative calibration: exterior low-level escape with uniform normal scale

The older escaping residual below loses its normal scale at infinity, so it
cannot isolate the need for a literal low-energy complement condition.  The
new Lean module `P2NearLevelGapCounterexample.lean` supplies that missing
separation.  Let

~~~
Q(x,y) = y [1 - (1 - exp(-x^2)) exp(-(y-1)^2)].
~~~

Its bracket is strictly positive.  Hence its literal zero fibre is exactly
the one smooth sheet `{(x,0) : x in R}`; there is no remote branch and every
point on the sheet is regular.  On the sheet, its normal derivative is

~~~
D_y Q(a,0) = 1 - (1 - exp(-a^2)) exp(-1) >= 1 - exp(-1) > 0.
~~~

Thus the normal scale has a uniform positive lower bound.  Nevertheless, the
fixed-height sequence `(n,1)` stays outside **every** fixed sheet strip
`|y|<rho` with `rho<=1` and satisfies

~~~
Q(n,1) = exp(-n^2) -> 0.
~~~

This proves a sharper P2-G0 fact than the old escape model: literal smooth
zero-fibre geometry plus a uniform normal scale still do **not** imply an
exterior residual gap.  The required near-level nonescape field must therefore
remain a named F-side hypothesis or be derived from an equally global property.
This particular witness is an obstruction to the geometry package, not yet a
posterior-escape theorem.

## Negative calibration: the escaping posterior residual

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

The proposed package now has two independent failure gates.  The intrinsic
complexity condition fails on a smooth, separated, locally regular residual
with actual posterior escape; the literal exterior-gap condition fails even
for a one-sheet residual with uniformly positive normal scale.  The next task
is not to tune an exponent or add a chartwise summability premise. It is to
prove that the complete P2-G0 F-side fields imply the physical allocation and
common likelihood envelope required by P2-G2.

Relevant checked antecedents are the profile and escape modules cited in
P2_PHASE_II_ROADMAP.md, together with the manuscript proof of the exact
energy identities. A Phase-II formal theorem may cite this note only after
the normal-scale and complexity definitions have been encoded without an
atlas field.
