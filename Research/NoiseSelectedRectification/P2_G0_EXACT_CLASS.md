# P2-G0 exact candidate class: intrinsic nonproper residual geometry

## Status

This file fixes the proposed theorem class before any global posterior theorem
is attempted.  It is a definition and a falsification target, **not** a proved
coarea, posterior-selection, or dynamic-flow statement.  It replaces the
ambiguous phrase "countably clean fibre" by conditions on a literal residual
map and its literal zero fibre.

## Ambient data

Let `F : R^d -> R^m` be `C^2`, let `y0 : R^m`, and set

~~~
Sigma = {x : F(x) = y0} = disjointUnion_{alpha in A} S_alpha,
~~~

where `A` is countable and each `S_alpha` is a closed embedded `C^2`
submanifold of codimension `r_alpha`.  Put `r_* = min_alpha r_alpha` and
require that at least one stratum has codimension `r_*`.  The posterior is

~~~
mu_epsilon(dx) = Z_epsilon^(-1)
  exp(-|x|^2/2 - |F(x)-y0|^2/(2 epsilon^2)) dx.
~~~

The candidate limit is supported only on the strata with codimension `r_*`.

## Intrinsic F-side fields

For `s in S_alpha`, let `N_s S_alpha` be the Euclidean normal space and

~~~
A_alpha(s) = DF(s) restricted to N_s S_alpha,
J_alpha(s) = sqrt(det(A_alpha(s)^* A_alpha(s))).
~~~

The class requires the following fields, each derived from `F` and the
literal fibre.

1. **Normal regularity.** `A_alpha(s)` is injective.  Its least singular
   value `sigma_alpha(s)` is therefore positive.  No separately chosen
   "normal Jacobian" is allowed.
2. **Usable normal geometry.** There are measurable `tau_alpha(s)>0` and
   `K_alpha(s)>=0` such that the literal normal-offset map
   `Phi_alpha(s,v)=s+v` is injective on `|v|<tau_alpha(s)`, and

   ~~~
   |F(s+v)-y0-A_alpha(s)v| <= K_alpha(s)|v|^2.
   ~~~

   We use only the derived radius

   ~~~
   u_alpha(s) = min(tau_alpha(s), sigma_alpha(s)/(2(K_alpha(s)+1))).
   ~~~

   Thus `|F(s+v)-y0| >= sigma_alpha(s)|v|/2` for `|v|<u_alpha(s)`.
3. **Physical incidence: strict first theorem class.** The first P2 theorem
   class requires the literal usable normal-tube images to be pairwise
   disjoint across distinct strata.  Their physical allocation is therefore
   the tubes themselves, their union is literal, and their cemetery is its
   literal complement.  This is a finite-dimensional condition on `F`, its
   fibre, and the derived radii; it is not an atlas certificate, an arbitrary
   chart priority, or a summable overlap weight.

   A later *incidence extension* may allow overlaps only after deriving a
   canonical allocation and proving normal-trace preservation from the actual
   geometry.  That extension is deliberately not an assumption or conclusion
   of the first P2 theorem.  It remains open rather than being hidden inside
   the word "allocation".
4. **Near-level nonescape.** For some `delta>0`,

   ~~~
   {x : |F(x)-y0| < delta}
     is contained in the allocated usable normal tubes.
   ~~~

   This is a residual condition, not a posterior-tail estimate.  The
   counterexample `P2NearLevelGapCounterexample.lean` shows it cannot follow
   from normal regularity, even for one smooth sheet with a uniform positive
   normal derivative.
5. **Intrinsic Gaussian complexity.** For one explicit exponent `q` generated
   by the normal-coordinate estimates, require finiteness of the single
   geometric quantity

   ~~~
   C_q(F) = sum_alpha integral_{S_alpha}
     exp(-|s|^2/2) / J_alpha(s)
     [1 + u_alpha(s)^(-q)
        + ((K_alpha(s)+1)/sigma_alpha(s))^q
        + ((K_alpha(s)+1)/sigma_alpha(s)^2)^q]
     dH^(d-r_alpha)(s).
   ~~~

   This is not a field of chart majorants and not a conclusion about
   `mu_epsilon`; it is a literal integral over `Sigma`.

## Exact intended conclusion

Only after P2-G1 and P2-G2 derive their missing local and global ingredients
may the following statement be promoted:

~~~
epsilon^(-r_*) Z_epsilon ->
  (2 pi)^(r_*/2)
  sum_{r_alpha=r_*} integral_{S_alpha}
    exp(-|s|^2/2)/J_alpha(s) dH^(d-r_*)(s),
~~~

and, for each bounded Lipschitz observable `phi`, the normalized posterior
expectation tends to the same weighted Hausdorff mixture with `phi(s)` in the
numerator.  In particular, this is a bounded-Lipschitz convergence statement
after tightness has been derived, not assumed.

## Falsification boundary

The class has already passed three nontrivial calibration gates:

- the published nonperiodic profile provides a positive mixed-codimension
  realization with exact energy identities;
- the old escaping posterior residual fails normal-scale/Gaussian-complexity
  control and loses actual posterior tightness;
- the new `Q(x,y)` witness has one regular sheet and a uniform normal scale,
  but violates near-level nonescape.

The profile calibration now discharges the strict literal-tube disjointness,
measurability, and literal low-energy-cover consequences directly from its
F-side data, without importing a certified atlas.  The remaining P2-G0
obligation is narrower and general: encode the same strict physical-tube
condition for a finite-dimensional residual class *without* making an atlas,
a summable envelope, a posterior law, or a coarea identity a structure field.
Only after that first general route is closed should an overlap/incidence
extension be designed.

## First formal F-side atom

`P2ResidualNonescape.lean` now formalizes the near-level part independently
of all normal-chart and posterior machinery.  `ResidualNonescapeData` consists
only of a residual, its target, a literal allocated set, and a positive level
whose residual sublevel is captured by that set.  It proves the exterior norm
and squared-energy barriers by contrapositive.  It also proves that the
one-sheet `Q` witness admits no such datum for any fixed strip of width at
most one.  This is intentionally only one component of the exact class: it
does **not** encode a chart atlas, a Gaussian envelope, a summability series,
or a posterior conclusion.

`P2StrictPhysicalIncidence.lean` formalizes the companion incidence atom:
a countable measurable family of literal tube images, pairwise disjoint as
physical sets.  It derives a measurable union, a measurable cemetery, unique
tube ownership, and the exact union/cemetery split.  Composing it with
`ResidualNonescapeData` yields the squared residual barrier on that same
cemetery.  This preserves the intended first theorem class: no least-index
partition is introduced to hide overlaps.

`P2NormalResidualGeometry.lean` formalizes the local normal-geometry atom
without treating its radius as free data.  From a real nonlinear residual, its
actual linear normal part, a positive scale, a geometric window, and a
quadratic remainder, it derives the usable radius
`min(tau, sigma/(2(K+1)))`, the half-scale nonlinear lower bound, and the
corresponding Gaussian likelihood envelope.  It does not construct frames or
inverse charts; those are the remaining P2-G1 obligations.

`P2AffineSheetGeometry.lean` is a separate minimum positive calibration of
the assembled residual-side atoms.  For the literal affine residual
`F(x,y)=y`, it derives the one physical strip allocation, near-level
nonescape, cemetery energy gap, and exact vertical normal linearization from
the residual itself.  It contains neither a posterior density nor a
precomputed coefficient/tail series.  It therefore demonstrates that the
strict P2-G0 conditions are jointly nonempty without falsely suggesting that
this one-sheet example settles the countable or variable-codimension route.

`P2NonperiodicSheetGeometry.lean` strengthens that calibration without
reverting to the published profile: for the polynomial nonperiodic residual
`F(x,y)=(1+x²)y`, the zero fibre is still the literal noncompact sheet, but
the actual normal derivative is the tangentially varying factor `1+x²`.
Lean derives its exact zero fibre, common strip nonescape, cemetery energy
barrier, and pointwise normal linearization from this `F`.  Thus the first
positive G0 route now exercises variable normal scale before any countable
tail or posterior theorem is imported.

The same module now supplies the exact local P2-G1 witness for this residual:
the inverse normal-residual chart is `w -> w/(1+x²)`, its determinant is the
reciprocal of the normal Gram factor `1+x²`, and the resulting set-integral
change-of-variables identity contains precisely that reciprocal.  This closes
the variable-scale **calibration** of the volume direction; it neither creates
general Borel normal frames nor supplies the uniform determinant/prior
envelope required for the general posterior theorem.

`P2PositiveProductNormalChart.lean` extracts this computation for the full
positive product class `F(s,v)=a(s)v`, assuming only the literal condition
`a(s)>0` for the fibrewise local statement.  It is intentionally not promoted
to the general `C^2` theorem class: product coordinates are given in advance,
whereas P2-G1 still must derive measurable normal coordinates from a general
embedded stratum and residual.
