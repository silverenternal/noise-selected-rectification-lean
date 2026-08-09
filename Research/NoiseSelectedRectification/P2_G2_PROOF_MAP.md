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
   every root tube at that same radius.  What remains is the *integral*
   assembly for the same cells: turn that uniform local bound into an actual
   isolated-tube likelihood estimate, then combine it with the closed root
   budget and the actual Gaussian prior.

## General P2 restriction

For a general countable mixed-codimension fibre, P2-G2 needs a corresponding
stratumwise Gaussian-Hausdorff packing statement.  The profile interval proof
is a fully checkable calibration, not a proof that arbitrary embedded strata
have the required complexity bound.  The intrinsic `C_q(F)` condition in
P2-G0 remains the proposed general geometric replacement and must be tied to
literal tube images before P2-G3 can use it.

## Acceptance gate

P2-G2 is promoted only after the finite packing inequality, its countable
limit, and the literal low-energy complement are all instantiated for the
same physical cells.  A theorem that proves only countability, only a compact
truncation, or only a chartwise majorant remains a partial result.
