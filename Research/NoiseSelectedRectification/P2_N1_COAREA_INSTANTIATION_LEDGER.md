# N1 coarea instantiation ledger: exact analytic bridge, no surrogate

> **Second-stage scope.** This ledger records only the N1/G2 analytic bridge.
> QTDS, the rejected original JMAA submission, R4, and R7 are preceding-stage
> archives and contribute zero to current novelty, completion, and
> submission-readiness accounting.

## Purpose

N1 needs a fibre-Hausdorff identity, not another ambient square
change-of-variables formula. This ledger freezes the analytic bridge before
any Lean interface is added. It is a proof plan, not a theorem declaration.

## External theorem and the form actually needed

**Source correction for the fixed target.**  The final NSR-S target is one
distinguished, locally regular slice, so its direct analytic dependency is
the *injective Euclidean area formula*, not an evaluation of the coarea
formula at a special level.  In Leon Simon's *Introduction to Geometric
Measure Theory*, Chapter 2, §3, Theorem 3.3 and its injective consequence
give the needed area formula.  This is exactly the fixed-slice conversion for
the inverse tangent map.  The coarea discussion in Simon Chapter 2, §7 remains relevant to the
surrounding ambient normal decomposition, but it is an integral over target
values and must not be evaluated pointwise at the selected target.

### 2026-08-10 primary-source check: the fixed-slice theorem

The bottleneck was checked against Simon's primary text, rather than a
secondary coarea summary: [*Introduction to Geometric Measure Theory*,
Chapter 2, §3, Theorem 3.3 (PDF p. 58)](https://lwmath.github.io/files/Simon_GMT.pdf).
After identifying the finite-dimensional tangent coordinate space with
\(\mathbb R^n\), it applies to a locally Lipschitz parametrisation on a
measurable subset of its domain.  Its injective special case identifies

\[
  \int_A J_f\,d\mathcal L^n=\mathcal H^n(f(A)).
\]

For NSR-S A3, the checked compact tangent cell is Borel (hence Lebesgue
measurable after the fixed finite-dimensional coordinate identification), is
contained in the open inverse-chart domain, and carries a locally Lipschitz,
injective inverse slice.  The paper proof must retain the restriction to an
open neighbourhood on which that locally Lipschitz map is defined;
compactness is not substituted for Simon's domain hypothesis.  The project's
`euclideanHausdorffMeasure` normalization is handled by the existing scalar
conversion lemmas, rather than claimed definitionally identical to Simon's
Hausdorff convention.

This source verifies only the fixed-slice tangential identity.  It does not
provide A4 frozen-to-live normal comparison, distinguished-target normal
rescaling, or the countable `G_q` tail bound; those retain their independent
NSR-S nodes.

Simon Chapter 2, §7, Theorem 7.3 (PDF p. 81) is the distinct coarea result.
It integrates fibre measures over target values.  It is therefore evidence
for the ambient disintegration vocabulary only, not a pointwise replacement
for the preceding injective fixed-slice application.

For a Lipschitz map `f : R^d -> R^r`, the Euclidean coarea formula is

```
integral_A h(x) J_r f(x) d x
  = integral_R^r (integral_(A ∩ f^{-1}(u)) h(x) dH^(d-r)(x)) d u,
```

where `J_r f = sqrt(det(Df Df*))`. On a canonical NSR-S owner cell we must
instantiate: (1) a C1 residual coordinate, hence Lipschitz after compact
shrinking; (2) the literal zero-slice identity from
`canonicalOwnedCell_forward_eq_target_iff_targetCoordinate_fst`; (3) the
derivative-derived normal Jacobian `data.normalGram` from
`P2NSRSNormalGramBase`; (4) the Borel/injective inverse from
`P2NSRSCanonicalCellCover`; and (5) the local reciprocal-determinant window
from `P2NSRSCanonicalCellDistortion`.

The stratum section itself is now Borel on every canonical closed subcell:
`P2NSRSCanonicalCellCover.isClosed_inter_canonicalOwnedCellClosedBall`
replaces the declared label by `forward = target` on that owner cell and
uses the literal `C²` residual's continuity.  Thus this is not an additional
stratum-measurability premise in the prospective coarea instantiation.

The coefficient field itself now has the required Borel representative.
On a live finite pivot cell, `P2NSRSPivotNormalScale` uses the Borel active
orthonormal frame as an actual basis of the intrinsic normal subspace and
proves that the determinant of its fixed derivative Gram matrix is precisely
the square of the frame-free NSR-S `normalGram`.  Summing the determinant
indicators across the finite, disjoint pivot partition yields a global Borel
scalar whose nonnegative square root equals `normalGram`.  This closes the
measurability prerequisite without a variable-rank matrix object or a
pseudoinverse.  It does not add a nonlinear coarea identity.

The complementary inverse-side identification is now also formal:
`P2NSRSInverseProductOwnership.exists_owned_inverseProductBall` selects a
literal range×kernel ball inside the existing chart target, and on that one
domain identifies the inverse-chart stratum section with the zero frozen
range coordinate.  This removes the remaining ambiguity between a direct
owner ball and an inverse product slice; it is still not the coarea identity.
The stronger
`exists_compact_lipschitz_owned_inverseProductSubcell` takes the minimum of
that ownership radius and the independently derived inverse-Lipschitz radius.
It produces one closed range×kernel product cell that is compact, Borel,
inside the literal chart target, inverse-Lipschitz, and has the same literal
zero-slice ownership equivalence.  This is the exact local domain to which a
future compact-cell Euclidean coarea statement must be applied.

## Calibrated joint product endpoint

The ordinary product residual is now stronger than a collection of unrelated
one-dimensional checks.  For a continuous positive scale `a`,
`P2PositiveProductNormalChart.lean` constructs the actual global
homeomorphism

```
(s, v) |-> (s, a(s) v),        (s, w) |-> (s, w / a(s)).
```

Its second coordinate is the literal residual and its inverse is the same
normal map used by the existing reciprocal-Gram COV theorem.  This gives a
joint tangential--normal coordinate calibration for the product model, with
no per-sheet choice and no unnamed quotient.  If `a` is differentiable, Lean
also derives the direct coordinate's actual `fderiv` and proves the full
two-dimensional ambient COV identity for every measurable cell.  The
strengthened calibration now proves the missing comparison as well: its full
determinant is exactly `a(s)` at every normal offset, hence equals the
derivative-derived normal Gram factor. `P2NonperiodicSheetGeometry`
instantiates this result on the literal residual `(1+s^2)v`. Extending this
from an explicitly triangular product residual
to an arbitrary NSR-S inverse chart still requires the nonlinear Hausdorff
coarea theorem above.

The product calibration now also has an exact finite-cell Fubini identity:
`integralOn_positiveProductDirectCoordinate_productImage_eq_iterated_normalGram`
combines the actual two-dimensional COV formula with Mathlib's
`setIntegral_prod`. For a measurable product cell `s × t` and an explicitly
integrable observable, it writes the physical integral as the iterated
tangential--normal integral with the literal `normalGramFactor` retained in
the integrand. This closes the product-model Fubini/rescaling atom with no
coarea axiom, posterior normalizer, or unproved interchange of integrals. It
is a calibration only: general NSR-S still needs a verified product
parametrisation and the fixed-level Hausdorff bridge.

The inverse direction is now equally literal. The pair
`integralOn_positiveProductInverseCoordinate_productCell_eq_reciprocalNormalGram`
and
`integralOn_positiveProductInverseCoordinate_productCell_eq_iterated_reciprocalNormalGram`
first prove Borelness of the physical preimage by the actual product
homeomorphism, then derive
`ds dv = normalGramFactor(s)⁻¹ ds dw` on a coordinate product cell and only
then invoke Fubini under an explicit integrability hypothesis. Thus the
nonlinear product calibration has the exact reciprocal coefficient and the
correct physical-to-normal orientation needed by A4. It does not establish
the corresponding identity for an arbitrary NSR-S inverse chart.

`P2NonperiodicSheetGeometry` now instantiates this inverse formula on the
literal noncompact residual `(1+s²)v`. Its theorem
`integralOn_nonperiodicSheet_inverseCoordinate_productCell_eq_iterated_reciprocalNormalGram`
therefore checks the entire physical-to-normal, reciprocal-Gram, Fubini chain
on a genuinely variable normal scale rather than leaving that direction only
at an abstract product class.

The direct-chart part of item (1) is now a proved Lean object, not an
informal compactness assertion: `P2NSRSLocalCOVCell`
`exists_compact_lipschitz_subcell_of_source_subset` takes any selected
positive source ball, replaces it by its radius-half closed ball, proves it
remains in the IFT source, and derives a `LipschitzOnWith` certificate from
the actual `C¹` ambientized chart.  Coarea will still need a compatible
product restriction and the relevant map direction; this result must not be
misread as a fibre disintegration theorem.

For the opposite map direction,
`P1RankSelectedInverseTubeDifferential`
`exists_lipschitzOnWith_rankSelectedOrthogonalProductChart_symm` derives a
Lipschitz germ of the **actual** rank-selected chart inverse at its base
product coordinate; its target-ball refinement proves that the chosen ball
lies in the literal `OpenPartialHomeomorph.target`, and the product metric
identity exposes it as a literal range×kernel ball with a compact
radius-half product subcell.  Thus neither local map needs a supplied
metric-bound field or an assumed product domain.  The remaining theorem node
is nonlinear coarea itself, including its Hausdorff normalization and
countable assembly.  The product-coordinate Borel-space bridge is still to
be instantiated explicitly; the compact-subcell theorem is parametric in the
standard Borel structures of the finite-dimensional range and kernel and then
supplies its Borel closed product cell.  The later cell instantiation must
make those canonical instances explicit rather than relying on compactness
alone.

Only then is the fibre coefficient `tangentDensity / data.normalGram` valid.
The square ambient determinant, normalized to one at a canonical base, is not
that coefficient.

## Formalization split

### A3 closure record

The selected-level, injective area-formula node is now instantiated in
`P2_N1_FIXED_SLICE_AREA_INSTANTIATION.md`.  That record names the literal
inverse tangent slice, the compact Borel domain, its checked injectivity and
Lipschitz bound, its positive continuous metric-Jacobian window, and the
project Hausdorff convention before invoking Simon's Theorem 3.3.  It closes
the analytic **fixed-slice tangential** identity only.  It must not be read as
an A4 normal-tube substitution, a generic coarea formalisation, or a proof of
the later countable `G_q` assembly.

1. Formalize compact-cell Euclidean coarea with Mathlib's exact Hausdorff
   normalization.
2. Instantiate it on each literal canonical cell, preserving the zero-slice
   ownership equivalence and deriving the cellwise `dH / J` formula.
3. Exhaust noncompact cells and the countable disjoint allocation using the
   single promoted `closedGridDerivedIntrinsicGqIntegrand`; no independent
   cell series is permitted.

Mathlib presently provides ambient square COV
`integral_image_eq_integral_abs_det_fderiv_smul`, but its checked source tree
contains no `coarea` theorem. Thus layer 1 is a genuine missing development,
not a configuration problem.

### 2026-08-10 library/source recheck

The current public [Mathlib Hausdorff-measure
documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Measure/Hausdorff.html)
confirms the useful but insufficient boundary: it supplies Hausdorff measures
as Borel measures and Lipschitz/anti-Lipschitz image inequalities, but not the
nonlinear level-set disintegration or normal-Jacobian equality required here.
This supports two safe uses of the current library--Borel/Hausdorff control of
already-derived compact cells and metric mass bounds--but it does **not**
license replacing the `dH / J` identity by a Lipschitz inequality.  The
analytic orientation remains the standard Euclidean coarea one:
`J_r f = sqrt(det(Df Df*))`, as in Federer's theorem and the coarea treatment
in Leon Simon's *Lectures on Geometric Measure Theory*.

On the present source gate, an additional public-source/code search found no
Lean, Isabelle, or Coq implementation that supplies the needed nonlinear
Euclidean Hausdorff coarea disintegration in a form reusable here.  This is
not a novelty claim.  It fixes the proof-engineering decision: retain
Federer's theorem as an explicitly cited external analytic node while building
only independently checkable local/calibration lemmas in Lean; do not create
a project-local axiom named `coarea`.

## Source boundary and failure tests

The analytic source is H. Federer, *Geometric Measure Theory* (1969),
Theorem 3.2.22 for coarea, together with the injective area formula used on
the fixed slice.  An accessible primary text is [Simon, Chapter 2, §3,
Theorem 3.3 (area) and §7 (coarea)](https://lwmath.github.io/files/Simon_GMT.pdf).

The source gate is exact: the fixed-slice map must be Lipschitz and injective
on the compact cell, with its metric Jacobian and the project Hausdorff
normalization instantiated; the separate ambient coarea input requires the
normal Jacobian `sqrt(det(Df * Df^*))`. The present square COV facts do not
imply either nonlinear theorem by themselves.

### 2026-08-11 library boundary check

The vendored Mathlib source was searched at the actual development revision.
`Mathlib/MeasureTheory/Measure/Hausdorff.lean` provides Lipschitz image
*inequalities* (`hausdorffMeasure_image_le`) and isometry identities; the
finite-dimensional linear equality used by this project is
`LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume` in
`Mathlib/Analysis/InnerProductSpace/NormDet.lean`.  No nonlinear Euclidean
area/coarea theorem was found.  This is a reproducible library fact, not an
assumption that the desired theorem is unavailable in principle.  It fixes
the honest proof split for this revision: invoke Simon's stated analytic
theorem in the manuscript, while Lean verifies every local hypothesis and
every downstream algebraic or measure-theoretic consequence that does not
presuppose that theorem.

### Fixed-level caveat

The usual coarea statement is integrated over almost every target level,
whereas NSR-S concerns one distinguished target which can be globally
singular. Therefore an a.e.-level formula cannot by itself prove the target
fibre claim. The proposed proof first restricts to the already-derived
compact inverse product cell on which the literal zero slice is identified
with one regular stratum, and only then applies the area/coarea calculation
to that concrete Lipschitz parametrisation. This is why zero-slice ownership
and inverse-product-cell validity remain separate N1 requirements.

- A supplied atlas, summable covering, posterior density, or target measure
  invalidates the intended F-side derivation.
- A zero slice not proved equal to the literal stratum must be rejected.
- Any non-unit Hausdorff convention constant must remain explicit.
- If global assembly needs an extra summable sequence, NSR-S must narrow.

### 2026-09-24 — same-chart fixed-slice middleware

`P2FixedChartAreaFormula.exists_owned_inverseTangentSlice_injective_area_interface`
now packages the actual fixed inverse-chart slice with its continuity,
injectivity, pointwise strict-derivative and derivative-injectivity hypotheses,
literal stratum ownership, and exact project-Hausdorff image identity on every
Borel subcell of one common closed tangent ball.  This is a same-chart
fixed-slice area interface only.  It does not supply normal rescaling,
`dH / normalGram`, a `G_q` majorant, a nonlinear tube/coarea identity, or
countable/global assembly.  See
`todo/N1_FIXED_SLICE_AREA_MIDDLEWARE_{BLUEPRINT,SEMANTIC_AUDIT,EVIDENCE}_20260924.md`.

### 2026-09-24 — same-cell Euclidean inverse measurability middleware

`P2N1EuclideanInverseMeasurability.exists_compact_owned_euclideanLocalInverse_aestronglyMeasurableCell`
uses the compact Borel Euclidean cell and `LipschitzOnWith` certificate from
`P2NSRSEuclideanInverseCOV` to prove strong a.e. measurability of the literal
strict inverse under that cell's restricted Euclidean volume.  Its source,
map, and restricted measure are all the same `WithLp 2` cell.  This is not a
density-integrability result and provides no normal rescaling, determinant
comparison, Fubini, coarea, `G_q` transfer, or fixed-level Hausdorff identity.
See `todo/N1_EUCLIDEAN_INVERSE_MEASURABILITY_{BLUEPRINT,SEMANTIC_AUDIT,EVIDENCE}_20260924.md`.

### 2026-09-27 — isolated actual-chart J versus source likelihood

`N2PeriodicOriginalSelectedIsolatedImageJLikelihoodBridge20260927` proves, under the original canonical nonescape and nonempty-zero-fibre premises, exact equality of the isolated actual-chart unweighted intrinsic image `J_i` and same-cell root-weighted physical likelihood charge `W_i(0)` at zero noise. At positive noise, `W_i(epsilon) <= J_i`; this is the wrong direction for transferring the proved `O(epsilon^2)` likelihood budget to epsilon-independent `J_i`. A reverse `J_i <= K W_i(epsilon)` is kernel-checked only under the explicit same-cell lower likelihood-mass hypothesis `prior(cell_i) <= K likelihoodMass_epsilon(cell_i)`. No such uniform hypothesis follows from the current upper likelihood estimate. This neither supplies generic fixed-level Hausdorff/coarea transport nor closes N2. See `todo/N2_PERIODIC_ORIGINAL_SELECTED_ISOLATED_IMAGE_J_LIKELIHOOD_BRIDGE_EVIDENCE_20260927.md`.
