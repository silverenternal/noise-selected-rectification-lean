# N1 normal/coarea closure contract: what remains after the local COV cell

## Status

`P2NSRSLocalCOVCell.lean` now proves the maximal conclusion justified by the
current N0 predicate: at every declared stratum point it derives a literal
measurable Euclidean ball, its named ambientized rank-selected chart and
image, local injectivity, the actual Fréchet derivative, a positive
determinant lower bound, arbitrary local determinant oscillation control, and
the original `F = target` zero-slice recognition.  The associated formula is
an ordinary square change-of-variables formula.

This does **not** close N1.  The remaining statement is not cosmetic: its
conclusion has a different measure-theoretic type.

## Exact missing theorem

For each literal stratum `S_alpha`, construct from `F` and the literal
stratification (not as a supplied atlas field):

1. a countable Borel partition by relatively embedded `C²` cells;
2. a Borel normal-coordinate map on each cell with a source, image,
   injectivity certificate and measurable inverse;
3. an area/coarea identity whose fibre-side density is
   `tangentDensity_alpha(x) / normalGram_alpha(x)`, rather than the ambient
   square Jacobian `|det D chart|`; and
4. a cellwise Jacobian distortion bound whose coefficient is eventually
   dominated by the one intrinsic `G_q(F)` integrand.

The global Borel *vector* frame is now already available:
`P2NSRSMeasurableNormalFrame.lean` derives it from `DF^*` and proves that its
active part is orthonormal and spans the true normal space at variable rank.
`P2NSRSLocalCOVCell` now also derives local Borel image and inverse control
from the actual chart (`MeasurableEmbedding` of the source restriction), so
the remaining issue is no longer a local Lusin--Souslin gap.  What remains is
a *stratumwise countable measurable cell/radius selection* whose collection
has the correct Hausdorff COV law.  The normal Gram must be the derivative-derived quantity already fixed
in `P2NSRSFibreSkeleton.normalGram`; it must not be reintroduced as a cell
weight.  The nonperiodic scalar sheet remains a calibration only: its exact
`1/J` formula proves the orientation, not the generic stratified result.

The local Lipschitz precondition itself is no longer a gap on the **direct**
canonical chart: `exists_compact_lipschitz_subcell_of_source_subset` shrinks
each positive source ball to a compact convex closed ball inside the selected
IFT source and derives `LipschitzOnWith` from the literal `C¹` chart.  The
actual inverse chart also has a formally derived Lipschitz germ at its base
product coordinate, shrinkable to an actual ball in its literal chart target.
The product metric rewrites that target ball as a range×kernel product ball.
Its radius-half compact product subcell remains inside the literal target and
inherits the inverse Lipschitz bound. The remaining issue is now the
nonlinear Hausdorff coarea/disintegration law itself and its countable
assembly.

The literal-stratum Borel issue is also now local rather than assumed:
`isClosed_inter_canonicalOwnedCellClosedBall` proves that a closed subball of
an owner source meets a declared stratum in a closed set, by identifying it
with the genuine `forward = target` level set.  It does not provide the
Hausdorff density of that set; that density is exactly the remaining coarea
bridge.

`P2NSRSInverseProductOwnership.exists_owned_inverseProductBall` additionally
ties the inverse product coordinates to the same literal stratum: on one
actual target product ball, inverse-chart membership in `stratum alpha` is
equivalent to equality of the range (normal) coordinate with its base value.
Thus an eventual coarea theorem will not need a second claimed slice-owner.
Its stronger
`exists_compact_lipschitz_owned_inverseProductSubcell` now makes this same
domain a compact Borel product subcell and simultaneously inherits the actual
inverse-chart Lipschitz bound.  There is consequently no remaining local
domain-matching, Borel-cell, or inverse-regularity premise to add by hand.
The missing conclusion is exactly the nonlinear Hausdorff coarea/
disintegration identity and its controlled countable assembly.

## Why the current N0 hypotheses are insufficient by themselves

`NSRSFibreSkeleton` deliberately permits any measurable disjoint
decomposition of the exact fibre.  `HasCleanStratumCompatibility` is a
pointwise statement about the residual level set, not a theorem that the
declared `stratum alpha` is locally an embedded branch or is locally separated
from all other strata.  Thus local IFT coordinates recognize the full target
fibre but do not identify a Hausdorff measure on a particular declared
stratum.  An arbitrary measurable refinement of one smooth fibre makes this
gap concrete.

Consequently the next theorem class must add a **derived geometric predicate**
on the literal strata: local embeddedness and a branch-separation/ownership
condition sufficient to turn the physical stratum into the selected local
zero slice.  This predicate may mention only `F`, `target`, and the literal
sets `stratum alpha`; it may not contain a prebuilt atlas, a summable sequence,
or a posterior estimate.  Its own content must be discharged in the periodic
and nonperiodic witnesses before it is used in NSR-S.

## Source record at the proof bottleneck

The relevant external theorem is Federer's Euclidean coarea formula (GMT,
Theorem 3.2.22): for a Lipschitz map between Euclidean spaces, integration of
a nonnegative/measurable integrand multiplied by the appropriate Jacobian
disintegrates over level sets with Hausdorff measure.  The public statement
records the Jacobian factor and the Hausdorff fibre measure explicitly:
<https://encyclopediaofmath.org/wiki/Coarea_formula>.  The needed tubular
normal-coordinate step is separate: it requires embedded-manifold/tubular
data, not merely nonzero derivative at one point.  Positive reach is one
standard sufficient route to a unique tubular projection; it is not yet a
consequence of the current N0 predicate.

For Borel images, the required descriptive-set-theoretic bridge is the
Lusin--Souslin theorem: a continuous injective map from a Borel subset of a
Polish space has Borel image and Borel inverse onto that image.  The local
square chart proves continuity and injectivity on its source; the missing
global cell selection is what makes this theorem applicable stratumwise.

## Lean dependency plan

1. Use the derived total Borel frame from `P2NSRSMeasurableNormalFrame.lean`
   and define `HasLocalStratumOwnership` as a proposition over the literal
   `forward`, `target`, and `stratum`, with no atlas fields.  The latter is
   now formalized in `P2NSRSStratumOwnership.lean`.
2. `P2NSRSPositiveWitnessOwnership.lean` now proves the ownership predicate
   for both literal positive witnesses after an explicit Euclidean/product
   transport: periodic sheet plus integer points, and the nonperiodic scalar
   sheet.  In particular, this condition is not an empty refinement of the
   class.
3. `P2NSRSLocalCOVCell` derives the local Borel image and measurable inverse
   control through Mathlib's `measurableEmbedding_of_fderivWithin`, after
   instantiating the actual source, derivative, and injectivity hypotheses.
4. `P2NSRSCountableOwnershipCover.lean` derives a countable open,
   branch-owned cover directly from literal ownership by the Euclidean
   Lindelöf theorem, then enumerates and canonically disjointifies it into
   Borel cells while preserving literal branch recognition.
5. `P2NSRSOwnedLocalCOVCell.canonicalTargetToAmbient` now fixes each local
   ambientization as the inverse of the derivative-derived rank-selected
   product equivalence.  Its selected ball now recognizes both the product
   zero-slice and the literal equivalence `forward z = target ↔ z ∈ S_alpha`.
   The actual canonical square COV coordinate has derivative and absolute
   determinant equal to the ambient identity and one at its own base point;
   this prevents its coordinate normalization from being confused with the
   intrinsic normal Gram.
6. `P2NSRSCanonicalCellCover.lean` makes that exact canonical ball/radius
   selection countable by Lindelöf and disjointifies the same sources.  The
   resulting Borel cells are subsets of named measurable embeddings and keep
   both direct literal ownership and their COV derivative contract.
7. `P2NSRSNormalGramBase.lean` proves the exact pointwise linear area
   identity for the true derivative on its canonical normal space: its
   Hausdorff multiplier is exactly `data.normalGram`, and the reciprocal is
   positive.  This fixes the intrinsic `J_alpha` orientation independently
   of the arbitrary square ambientization.
8. Promote that base identity to a nonlinear cellwise inverse determinant
   / Hausdorff identity, then prove its `G_q`-dominated distortion and global
   `dH / J` assembly.  N2
   may consume that result, but cannot replace it.

`P2NSRSCanonicalCellDistortion.lean` now discharges the portion of step 8
that is available from square COV alone: for every prescribed positive
tolerance it derives a named canonical owner cell, proves that its actual
ambient determinant lies in `(1-delta, 1+delta)`, and obtains the matching
reciprocal bounds.  This is a usable nonlinear *local* error window.  It does
not convert the ambient inverse determinant to a fibre Hausdorff density, and
it does not supply the global `G_q` majorant; those are still the coarea
bridge and assembly obligations.

No completion claim for N1 is valid until step 8 is closed without
`sorry`, user axioms, or an opaque analytic bridge.

## Formalization boundary after the source check

Federer's Euclidean coarea theorem is precisely the analytic theorem needed
at step 8: it disintegrates a Lipschitz map against Hausdorff measure on its
level sets.  Mathlib presently supplies the ambient finite-dimensional
change-of-variables machinery used by `P2NSRSLocalCOVCell`, and its Hausdorff
library supplies measure primitives and the linear area identity already used
in `P2NSRSNormalGramBase`; it does not supply this nonlinear Euclidean coarea
disintegration as a ready-to-instantiate theorem.  Therefore N1 cannot be
honestly closed by composing existing square-COV lemmas.  The next formal
node must formalize the local submersion/coarea bridge and instantiate every
Lipschitz, measurability, and level-set hypothesis for the canonical cells.
See `P2_N1_NONLINEAR_COAREA_BLUEPRINT.md`; this is a mathematical dependency,
not a missing configuration or an atlas field to add by hand.
