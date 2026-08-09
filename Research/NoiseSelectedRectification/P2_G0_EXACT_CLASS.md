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
3. **Physical incidence.** The union of the literal usable normal tubes is
   equipped with a measurable physical allocation obtained from their actual
   geometry.  The proof must show either that the tubes are disjoint after
   shrinking by the derived radii, or that overlaps admit a stated
   lowest-codimension incidence allocation with no multiplicity loss.  An
   arbitrary chart priority or a separately assumed summable overlap weight is
   excluded.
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

The remaining P2-G0 obligation is to replace the prose incidence condition by
a finite-dimensional measurable statement that is strong enough for P2-G2 yet
does not smuggle in an atlas certificate or a posterior conclusion.
