# N0 proof map: NSR-S is an F-side statement, not an atlas interface

## Purpose

This is the lower-case blueprint for N0.  Its job is deliberately limited:
freeze the objects that a later theorem must **derive** from the residual, and
separate them from the chart-level results already available in the tree.  It
does not prove the posterior law or manufacture a normal bundle.

## Exact object chain

Let `F : R^d -> R^m`, `y0 : R^m`, and let the literal fibre be a countable
disjoint union of embedded strata `Sigma = disjointUnion S_alpha`.

1. **Derived differential object.** At `s in S_alpha`, set

   ~~~
   A_alpha(s) = DF(s)|N_s S_alpha,
   J_alpha(s) = sqrt(det(A_alpha(s)^* A_alpha(s))).
   ~~~

   The Lean skeleton may use the rank-selected derivative range to represent
   this map, but it may not store a precomputed `J_alpha`, normal frame, or
   coordinate equivalence as a field.

2. **Derived local window.** The only usable radius is

   ~~~
   u_alpha(s) = min(tau_alpha(s), sigma_alpha(s)/(2(K_alpha(s)+1))),
   ~~~

   where `tau`, `sigma`, and `K` are respectively a certified local Taylor
   window, the least normal singular lower scale of `DF`, and the actual
   quadratic Taylor remainder.  `P2NSRSDerivedNormalScale` defines
   `sigma(x) = (1 + ||(DF|N_x)^{-1}||)^{-1}` directly from the rank-selected
   derivative equivalence and proves its lower-bound inequality.
   `P2NSRSDerivedLocalGeometry` defines the exact residual Taylor error,
   a certified window predicate, its maximal envelope, and an F-derived
   chosen certificate.  The existing `usableRadiusFrom` is only the fixed
   algebraic combination; it is no longer an admissible API for caller-supplied
   `reach` or `remainder` in the NSR-S route.

   **Current boundary.** Classical selection of a local certificate does not
   establish that the selected window/remainder is measurable.  The final
   class must prove or canonically construct a measurable selection from the
   `C^2` residual; it may not add a measurable radius field.  Similarly, the
   supremal envelope is a derived envelope, not automatically a certified
   endpoint.  These are N0 proof obligations, deliberately kept visible.

3. **Literal physical allocation.** The images of the usable windows form a
   strict disjoint family.  The allocation is their union and the cemetery is
   its literal complement.  Near-level nonescape is then a statement about
   the residual sublevel, and gives the cemetery energy gap by contraposition.
   No least-index allocation may occur.

4. **One intrinsic global quantity.** With `d_alpha = dim S_alpha`, the
   target budget is the actual Hausdorff integral

   ~~~
   G_q(F) = sum_alpha integral_{S_alpha}
     exp(-|s|^2/2) / J_alpha(s)
     [1 + u_alpha(s)^(-q)
        + ((K_alpha(s)+1)/sigma_alpha(s))^q
        + ((K_alpha(s)+1)/sigma_alpha(s)^2)^q]
     dH^(d_alpha)(s).
   ~~~

   The promoted Lean pointwise object is `closedGridDerivedIntrinsicGqIntegrand`: it uses the
   normal Gram only for the reciprocal volume coefficient and the distinct
   Borel finite-pivot Cramer lower scale for Taylor penalties.  It is a displayed
   condition on the fibre geometry.  A later proof must
   derive, from this single integral, the countable tail and every local
   dominated-convergence envelope.  It may not append `Summable` as another
   hypothesis.

## Clean-stratum compatibility bridge (formal N0 node)

For the current finite-dimensional formal boundary, a literal stratum is
accepted at a point only when the actual residual has `C^1` regularity and
the local projected-fibre compatibility predicate holds there.  This is a
property of the literal `F` and a neighbourhood of that point; it is neither
a global atlas nor a posterior/tail premise.  The resulting theorem must
derive a neighbourhood on which the rank-selected IFT chart recognizes the
**original target fibre**, and must identify the skeleton Gram factor with the
true normal restriction.  It may not replace the original fibre by a
projected fibre without this compatibility proof.

Failure mode: rank information alone can enlarge a projected fibre.  The
explicit compatibility premise stays visible until a future clean-embedded
stratum theorem derives it from a more geometric definition.

## Dependency and falsification map

| NSR-S field | Existing reusable result | Required new derivation | Failure witness |
| --- | --- | --- | --- |
| normal Gram | `P1CleanStratumLocalGeometry` / `P2PositiveProductNormalChart` | connect the derivative range to the literal stratum normal on measurable cells | rank-only information without fibre compatibility |
| usable radius | `P2NSRSDerivedNormalScale`, `P2NSRSDerivedLocalGeometry` | prove a measurable canonical Taylor-window selection from `F`; use the derived normal lower scale rather than Gram determinant as `sigma` | shrinking scale/remainder regimes |
| physical nonescape | `P2ResidualNonescape`, `P2StrictPhysicalIncidence` | derive literal strict tubes from the same usable windows | `P2NearLevelGapCounterexample` |
| global complexity | `P1GqIntrinsicCellTail`, `P1SingleIntegralEnergyAtlasBridge` | turn the Hausdorff `G_q(F)` into chart-cell masses without a supplied atlas budget | `P1EscapingTubeComplexity` and actual posterior non-tightness |
| posterior quotient | `P1CertifiedPhysicalAtlasTheorem`, `P1ActualPosteriorAssembly` | instantiate their conditional certificate from preceding rows | any missing live denominator or common partition |

## Comparator implications to prove or refute

For each source, N0 records the exact four questions.  A “different setting”
label is insufficient.

1. Do NSR-S hypotheses imply the source hypotheses?
2. Do the source hypotheses imply NSR-S hypotheses?
3. Does the source conclusion imply the NSR-S ambient posterior BL law?
4. Does the NSR-S conclusion imply the source conclusion?

Current expected boundaries are: Léger--Vialard and Cottom--Olsson are
one-regular-graph/local comparators; Ievlev uses compact finite strata and a
supplied adapted disintegration; Minea--Păltănea is compact and isolated;
Barbe concerns moving asymptotic sets; singular learning is a different
large-sample regime.  Each expectation must become either a cited proof, a
counterexample, or an explicit unresolved item before N0 is complete.

## Tao-style workflow gate

For every subsequent Lean module, add a short section to this proof map first
containing: theorem statement, the preceding nodes used, the analytic step
not provided by Mathlib, and a failure mode.  Only then formalize.  A green
Lean declaration with an unmatched blueprint node is not promotable.

## Measurable certificate-selection subproblem (N0-live)

The local certificate correspondence is

~~~
  C(x) = { (r,K) in (0,1] x [0,infty) :
           |R(z)-R(x)-DR(x)(z-x)| <= K |z-x|^2
           for every z in B(x,r) }.
~~~

`P2NSRSDerivedLocalGeometry` defines this correspondence literally. A
classical `choose` witness is useful for pointwise radius algebra, but it is
not a Borel construction and therefore cannot enter a Hausdorff integral.
The next proof node must proceed in the following order.  The `C² ->`
integer-grid-existence part of step 1 is now formalized; it uses Mathlib's
line-segment mean-value lemma on the first-order Taylor error, followed by a
downward-radius/upward-remainder Archimedean rounding argument.

1. First attempt the stronger canonical route in
   `P2_N0_CANONICAL_GRID_BLUEPRINT.md`: prove Borelness of integer-grid
   certificate layers, then take their least index.  Use a closed-ball,
   continuous two-point Taylor inequality for the layer proof; do not call an
   unverified projection Borel. This avoids a general selection theorem
   entirely.
2. If that fails, prove that an explicitly **closed, bounded** truncated
   correspondence `C_M(x)` has Borel graph (or the stronger
   lower-measurability formulation) from the `C²` residual. Strict balls and
   `r>0` are not closed-valued, so they cannot simply be fed into a selection
   theorem.
3. Apply Kuratowski--Ryll-Nardzewski only after checking its actual
   hypotheses: nonempty closed values in a Polish target and weak
   measurability. If only a Borel/analytic graph is available, record the
   weaker Jankov--von Neumann conclusion and do not call it Borel.
4. Use a fixed rational shrink (for example `r/2`) to recover a strict
   certified window. This avoids asserting that a supremal radius is itself
   certified.

Reference boundary recorded before formalization: the classical
Kuratowski--Ryll-Nardzewski selection theorem gives a measurable selector
for a weakly measurable correspondence with nonempty closed values in a
Polish space; “Borel graph” by itself is not silently treated as that
hypothesis. A modern statement of the compact-valued form is recorded in the
local research ledger, with the original source retained for final
paper-level citation.

## 2026-08-10 bottleneck protocol: closed-grid Borel layers

**Statement.**  For a literal finite-dimensional `C²` forward map, every
fixed closed-grid Taylor-certificate layer is Borel; its least valid index,
radius, and remainder are Borel and its closed-ball condition implies the
strict-ball condition used by `G_q`.

**Predecessors.**  The exact residual, the formalized
`ContDiff R 2 -> HasIntegerTaylorCertificates` node, and the existing
`Nat.find` selector measurability result.

**Proof decomposition.**  (i) define the certificate after the compact-unit
ball rescaling `z = x + r u`; (ii) prove its implication to the strict
certificate; (iii) prove fixed-index closedness from continuity of `F` and
`fderiv F` and arbitrary intersections over that compact ball; (iv) reuse
the already-green least-index result and test both declared witnesses.

**Failure gate.**  If a layer is only analytic, or the closed certificate
does not imply the strict certificate at the selected scale, N0 stays open
and the proof switches to the explicitly truncated KRN route.  It may not
describe the selector as Borel.

**Working method.**  This is the blueprint/dependency-graph discipline used
in Tao's PFR formalization: fix a human statement and its predecessors first;
a locally green lemma does not make a global theorem green until its ancestor
chain closes.  See <https://terrytao.wordpress.com/tag/blueprint/>.

**Witness check.**  `P2NSRSWitnessC2Entry` now instantiates this entire
closed-grid Taylor route on the actual periodic mixed-codimension residual:
the transported `F` is explicitly `C²`, every fixed layer is Borel, and the
least index, radius, and remainder are Borel.  The escaping residual is not
misdescribed as a second positive instance.  `P2NSRSEscapingWitnessC2Entry`
now also transports that literal scalar residual into a one-dimensional
NSR-S skeleton with its exact integer fibre and proves the same `C²`, closed
layer, least-index, window, and remainder facts.  Its sharpness separation
remains explicit: the local selector is green, while the previously proved
global complexity/nonescape and realised posterior-tightness gates fail.

## 2026-08-10 bottleneck protocol: normal scale without a hidden choice

**Statement.**  On each Borel pivot-pattern cell, construct a normal lower
scale from a fixed finite Gram matrix of `DF`; its entries are Borel and the
inverse is represented by an adjugate/determinant formula on the positive
determinant cell.  Glue the finitely many values by the already-selected
pivot pattern.  This must replace—not merely coexist with—the current
choice-dependent inverse-equivalence scale in the live integrand.

**Predecessors.**  `P1CleanStratumBorelPivotAtlas` supplies Borel pivot
cells and a Borel active normal frame.  `P2NSRSDerivedNormalScale` supplies
the analytic lower-bound target.  Fixed finite-dimensional linear algebra
supplies `A^*A` positive definite and
`A^\dagger=(A^*A)^{-1}A^*` under full column rank.

**Proof decomposition.**  (i) fix a pivot pattern; (ii) form the finite Gram
matrix in that fixed frame and prove Borelness of its entries; (iii) prove
positivity of its determinant from the active-normal injectivity; (iv) define
the inverse by adjugate/determinant, prove a conservative lower bound, and
(v) glue over the finite Borel partition.  The final theorem must explicitly
state measurability and the active-normal lower-bound inequality.

**Green boundary (2026-08-10).**  Steps (i)--(iii) are now formalized in
`P2NSRSPivotNormalScale`: the derivative-image family is linearly independent
on its matching cell, its Gram is positive definite, and its determinant is
strictly positive.  The inverse is the explicit total
adjugate-over-determinant formula, not a pseudoinverse; each entry is Borel
and agrees with the genuine matrix inverse on the live cell.  The actual
quantitative node is now also green, by a deliberately elementary Cramer's
route.  Let `V` be the fixed derivative-coordinate matrix and put

~~~
  L = (V^*V)^{-1}V^*,       M = sum_{i,k} |L_{ik}|.
~~~

Lean proves `L(Vc)=c`, bounds each Euclidean output coordinate by the norm
through the standard orthonormal basis, sums the resulting triangle bounds,
and then lifts the coefficient statement through the active orthonormal
normal frame.  Hence, on the matching pivot cell,

~~~
  (1 + M)^(-1) |u| <= |DF(x) u|    for every u in N_x.
~~~

No variable-rank operator norm, spectral minimization, or hidden choice is
used.  The finite cell partition glues the **left-inverse** (not merely
`G^{-1}`) entry mass into `gluedPivotDerivativeCramerScale`; this scale is
Borel, strictly positive, reduces exactly to its matching cell, and carries
the displayed normal lower bound.  `closedGridDerivedIntrinsicGqIntegrand`
now consumes that scale as its live `sigma`; the older inverse-equivalence
scale remains only a comparison lemma and is no longer on the promoted path.

The formerly inline radius is now the named
`closedGridDerivedUsableRadius`.  Its strict positivity follows solely from
the least closed-grid window, the Cramer-scale positivity, and the
nonnegative least grid remainder; its Borelness is proved by composing those
three already-Borel quantities with the fixed `usableRadiusFrom` formula.
This closes the local window/scale/remainder positivity and measurability
chain without adding a radius field to NSR-S.

The retained generic and pre-Cramer functions are explicitly fenced in
`P2_N0_LEGACY_INTERFACE_BOUNDARY.md`; they cannot be cited as the live path.

This follows the blueprint discipline rather than treating a successful
matrix calculation as a global theorem: the next open node is only the
separate finite/positive window and global NSR-S assembly, not normal-scale
measurability.  Tao's proof-blueprint/DAG methodology remains the action
constraint for that node; see <https://terrytao.wordpress.com/tag/blueprint/>.

**Failure gate.**  A theorem merely saying that a Moore--Penrose inverse
exists, or a scale defined through a classical equivalence, is insufficient:
it leaves the Borel claim unproved.  If fixed-frame dimensions cannot be
kept constant on a cell, split the cells further; do not invoke a variable
rank pseudoinverse as a black box.
