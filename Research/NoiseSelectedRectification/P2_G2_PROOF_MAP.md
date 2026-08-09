# P2-G2 proof map: literal allocation and Gaussian packing

## Purpose and current boundary

P2-G2 is the noncompact assembly step for the strict first theorem class.  It
must turn literal geometry into a countable, quantitatively summable family;
it must not introduce either a selected enumeration or a `Summable` field.

The profile calibration has already closed two preliminary facts in
`P2ProfileRootCountability.lean`:

1. literal root tubes are pairwise disjoint, open and nonempty, hence the
   root set is countable in the separable ambient plane;
2. the same uniform separation makes the root set closed and discrete, hence
   its intersection with every bounded set is finite.

Neither fact alone proves the Gaussian tail.  In particular, countability is
not a license to state a countable Tannery interchange.

## Quantitative packing lemma to prove

Let `Z subset R` have separation `a > 0`: distinct roots satisfy
`|r-s| >= a`.  Put `b = a/4` and use the literal intervals

~~~
J_r = (r-b, r+b).
~~~

They are pairwise disjoint.  For `x in J_r`, the elementary inequality

~~~
r^2 >= x^2/2 - (r-x)^2 >= x^2/2 - b^2
~~~

gives the pointwise comparison

~~~
exp(-r^2/4) <= exp(b^2/4) exp(-x^2/8).
~~~

Integrating on `J_r`, and first summing only over a finite root subset `E`,
should yield

~~~
sum_{r in E} exp(-r^2/4)
 <= exp(b^2/4)/(2b) * integral_R exp(-x^2/8) dx.
~~~

The right side is finite by the real Gaussian integrability theorem.  The
countability/local-finiteness result then permits monotone enlargement of
finite subsets, which yields the actual root-weight summability.  This route
has three useful properties:

- it derives the tail from physical separation rather than a cell enumeration;
- it remains valid for nonperiodic roots;
- it exposes the exact dependence on the separation scale, needed by the
  global profile constants.

## Formal implementation order

1. Formalize `J_r` and pairwise disjointness for `b=a/4`; keep the strict
   inequalities explicit so that endpoint coincidences cannot silently create
   multiplicity.  `P2ProfileRootCountability.lean` now also identifies each
   `J_r` with its open interval, proves measurability, computes its Lebesgue
   volume as `a/2`, and proves the corresponding constant set-integral
   identity in the real integral convention.
2. Prove the finite-subset integral estimate.  The proof needs measurable
   intervals, finite additivity over pairwise disjoint sets, and the displayed
   elementary exponent comparison.  This is now formalized for literal
   finite root subtypes via `integral_biUnion_finset`; no numerical indexing
   of the roots is introduced.
3. Convert the finite estimate to a `tsum`/measure-theoretic summability
   statement using the already-derived root countability; no chosen ordering is
   permitted.  This is now closed for the profile: Lean proves the scaled and
   unscaled `exp(-r^2/4)` root budgets by `hasSum_integral_iUnion` over the
   literal root subtype.
4. Combine the root budget with the profile's local rank-two likelihood bound
   and the literal exterior residual gap.  The first required complement
   statement is now formalized in `P2ProfileLiteralComplementGap.lean`:
   outside the literal union of `|y|<1/2` and all root tubes, the actual
   two-dimensional energy is bounded below by
   `min(rho^2/4, eta^2/4)`.  Its half-gap sublevel cover and measurability are
   also derived from physical separation.  `P2ProfileIsolatedRescaling.lean`
   now supplies the matching finite-noise rank-two exponent lower bound on
   every root tube at that same radius.  `P2ProfileIsolatedTubeMass.lean`
   now closes the isolated part of the integral assembly for the same literal
   cells: it starts from the one ambient density, uses the exact affine
   `epsilon^2` Jacobian, integrates the root-uniform two-normal majorant, and
   proves a genuine per-root bound

   ~~~
   integral_{rootTube r} p_epsilon <= epsilon^2 C(c,rho) exp(-r^2/4).
   ~~~

   The module then sets `sigma = min(rho_density,rho_physical)` explicitly,
   so the density window and pairwise-disjoint physical tubes are one
   compatible family rather than unrelated existential witnesses.  Its
   `integral_iUnion` theorem and the derived Gaussian root series give the
   actual countable isolated-branch `O(epsilon^2)` bound.  The remaining
   profile assembly is the selected-sheet evidence estimate and the physical
   complement likelihood remainder at that same compatible radius.

   The selected-sheet route is now split cleanly across
   `P2ProfileSheetEvidence.lean` and `P2ProfileSheetChangeOfVariables.lean`:
   the first defines the rescaled *actual* ambient density, proves pointwise
   convergence to the normal-Gram kernel, its integrable majorant, and a
   strictly positive limiting integral; the second proves the exact ambient
   `epsilon`-Jacobian identity on the matching closed physical strip.  Their
   composition is a genuine first-order strip-evidence limit and an eventual
   lower bound for the full evidence.  This does **not** yet identify the
   full evidence asymptotic.  `P2ProfileComplementRemainder.lean` now also
   attaches the literal strict physical complement to that floor: its actual
   mass is bounded by a fixed Gaussian-prior mass times the gap exponential,
   and its normalized posterior weight tends to zero.
   `P2ProfileSheetObservable.lean` now proves the matching bounded-continuous
   observable DCT for the actual rescaled density and the exact closed-strip
   observable change-of-variables identity.  Thus the scaled selected-sheet
   numerator limit is closed before normalization.
   `P2ProfileSheetBoundary.lean` now proves that this closed strip agrees
   almost everywhere with the strict, root-disjoint physical sheet and
   transports both the evidence and observable limits to that literal set.
   The full numerator/evidence quotient is now assembled in
   `P2ProfileFullObservable.lean`, and its finite/limit probability-measure
   packaging is closed in `P2ProfilePosteriorMeasure.lean`.  In parallel,
   `P2ProfileRootPosteriorRemainder.lean` divides the already-derived literal
   countable root-union `O(epsilon^2)` estimate by the same full-evidence
   floor and proves its posterior weight tends to zero.  Neither result alone
   identifies the selected-sheet numerator for a general observable.

## General P2 restriction

For a general countable mixed-codimension fibre, P2-G2 needs a corresponding
stratumwise Gaussian-Hausdorff packing statement.  The profile interval proof
is a fully checkable calibration, not a proof that arbitrary embedded strata
have the required complexity bound.  The intrinsic `C_q(F)` condition in
P2-G0 remains the proposed general geometric replacement and must be tied to
literal tube images before P2-G3 can use it.

## Completed profile subroute: isolated likelihood assembly

The profile proof was deliberately split into four noncircular lemmas. The
fixed root subtype, rather than an arbitrary natural-number enumeration,
remains the index throughout.

1. Define the actual nonperiodic ambient density

   ~~~
   p_epsilon(x,y) = exp(-(x^2+y^2)/2)
      exp(-|F_g(x,y)|^2/(2 epsilon^2)).
   ~~~

   The positivity and density definitions are formalized in
   `P2ProfileGaussianDensity.lean`; the literal two-normal
   change-of-variables identity is now formalized in
   `P2ProfileIsolatedChangeOfVariables.lean` on every measurable coordinate
   set. Its Jacobian is exactly `epsilon^2`; no branch-labelled density is
   allowed. The actual density integrability, root-box selection, and
   root-box-to-full-space majorant integration are now formalized.
2. Combine `P2ProfileIsolatedRescaling` with

   ~~~
   (r + epsilon u)^2 >= r^2/2 - epsilon^2 u^2
   ~~~

   and a small-noise threshold depending only on the shared coercivity
   constant `c`. This is now formalized in
   `P2ProfileGaussianDensity.lean`: it produces one product-Gaussian
   majorant times `exp(-r^2/4)`, uniform in the literal root `r`. The
   threshold is explicitly `(1-rho)c/2`, so the proof records rather than
   hides the amount of likelihood coercivity consumed by the shifted prior.
3. Integrate that majorant to obtain the *per-root* actual estimate

   ~~~
   integral_{rootTube r} p_epsilon <= C epsilon^2 exp(-r^2/4).
   ~~~

   The constant may depend on the F-side common radius and coercivity, but
   not on `r` or on the finite root subset. **Closed.**
4. First sum the real integrals over finite literal root subsets; then use
   the already-proved `Summable (fun r : roots => exp(-r^2/4))` and the
   physical pairwise disjointness to obtain the countable isolated-branch
   `O(epsilon^2)` estimate. **Closed** through the literal root subtype and
   `integral_iUnion`. The selected-sheet evidence floor is now closed by the
   exact physical sheet change of variables, and the strict literal
   complement is now normalized to zero from its real-density exponential
   remainder, and the countable root union is normalized to zero from its
   literal `O(epsilon^2)` estimate.  `P2ProfileSheetObservable.lean` also
   closes the selected-sheet bounded-observable DCT and exact closed-strip
   numerator identity.  `P2ProfileSheetBoundary.lean` closes the zero-measure
   strip-boundary reconciliation and transports both limits to the strict,
   physically disjoint sheet.  The full numerator/evidence quotient and
   bounded-Lipschitz assembly are now complete in
   `P2ProfileFullEvidence.lean`, `P2ProfileFullObservable.lean`, and
   `P2ProfilePosteriorMeasure.lean`, without replacing physical allocation by
   an atlas convention.

This route exposes a genuine proof risk: the prior-shift inequality and the
likelihood coercivity must leave a positive Gaussian exponent after choosing
the common small-noise threshold. If that inequality fails for the proposed
profile constants, the theorem route fails rather than being repaired by a
new summability assumption.

## Acceptance gate

P2-G2 is promoted only after the finite packing inequality, its countable
limit, and the literal low-energy complement are all instantiated for the
same physical cells.  A theorem that proves only countability, only a compact
truncation, or only a chartwise majorant remains a partial result.
