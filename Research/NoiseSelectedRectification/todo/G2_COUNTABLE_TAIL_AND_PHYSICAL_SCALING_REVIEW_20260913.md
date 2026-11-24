# Countable-tail gap and physical scaling semantic review

Reviewer: `g2_owner_multiplicity`. This is a bounded read-only mathematical
review of the current sources, not a new Lean theorem or a claim that G2-2
is complete. No integration files or reviewed Lean modules were changed.

## Scaling review: pass

`P2NormalOnlyAffineRescaling.lean` uses
`S_epsilon(a,t) = (a0 + epsilon • a,t)` with `epsilon > 0`.
Its pushforward is `epsilon^(-dim A)` times `volume_A.prod nu`.
Translation contributes no factor; the tangent measure is unchanged. Thus
the integral of `f ∘ S_epsilon` equals the integral of `f` divided by
`epsilon^(dim A)`. A fixed cell becomes the moving **preimage**
`S_epsilon ⁻¹' C`, exactly as used by the indicator theorem. The measurable
equivalence justifies identities for total Bochner integrals; it does not
supply integrability or permit a limit interchange on its own.

`P2LinearProductRescaling.lean` defines its positive factor `h(e)` by the
literal identity `e_* volume_E = h(e) • (volume_A.prod volume_T)`.
Consequently `integral_(e^-1 C) f(e w) = h(e) integral_C f` has the correct
direction. Composing with the normal-only affine theorem multiplies by
`h(e)` once, and introduces no tangent noise power. No unjustified
isometry or determinant-one convention is used for `e`.

## Actual physical rectangle review: pass

Reviewed `P2ActualPhysicalRectangleLimit.lean`, the definitions and returned
geometry in `P2ActualFullRectangleDCT.lean`, and the actual Gaussian COV
statement in `P2NSRSEuclideanLocalGaussianCOV.lean`.

The exact domain is `Xi '' C`, with
`C = eLp^-1 (closedBall p0.fst r × closedBall p0.snd r)`.
The radius and target membership, agreement with the chart inverse, and
`ContDiffAt 1 Xi` certificates all come from the same full rectangle DCT
theorem. The proof does not replace that rectangle while transporting mass.

Write `eRaw = e.trans eLp`. The existing square COV integrand contains
`abs(det D(Xi ∘ e)(w))`, the actual Gaussian prior density, and the actual
likelihood. `actualRawMultiplier` evaluates precisely this derivative at
`e.symm (WithLp.toLp p)`. The `hpoint` identity evaluates it at `p=eRaw w`,
so that point simplifies to `w`; it neither freezes the Jacobian nor inserts
a second determinant. The set `e^-1 C` is definitionally `eRaw^-1 C0`.

Applying the linear transport contributes `h(eRaw)` exactly once. Normal
affine substitution then divides by the dimension of `range DF(x)`, which
is definitionally `data.normalRank x`. The final indicator and actual
residual/multiplier are those of the full normal-times-tangent DCT.
Multiplication of that established limit by the fixed Haar factor therefore
gives the stated physical mass limit.

Scope: this is the F-derived owned inverse rectangle, not every unchanged
countable allocated Borel cell. The coefficient remains a coordinate
integral. Its intrinsic Hausdorff identification, positivity, countable-tail
uniformity, and a posterior weak limit are not proved by this transport.
Root already reported focused kernel verification with standard three
axioms; this review did not rerun its build or audit.

## Precise remaining countable-tail gap

The available source estimate is
`mass_epsilon(A_n) <= K_n * epsilon^(rank DF(base_n))`, where the proof
derives `K_n` from `(prior.normalizingConstant / r_n)` times a compact-image
Gaussian constant. There is no proved summability of these `K_n`, nor a
uniform comparison to the actual intrinsic slice charge.

The actual zero-slice charges are summable, with total at most the single
intrinsic `G_q` mass. This fact alone does not relate ambient positive-noise
mass to those charges. `P2NSRSEmptySliceDomination` already proves that an
actual positive-volume cell with empty labelled slice would rule out any
own-slice mass domination. It does not assert that such a cell exists in the
particular chosen cover. Owner multiplicity also cannot be inferred merely
from countable indexing or one stratum label.

For minimal rank `q`, a sufficient missing conclusion on the existing source
tail is the correctly ordered statement

`forall eta > 0, exists finite sourceHead, exists delta > 0,`
`  forall 0 < epsilon <= delta,`
`    epsilon^(-q) * mass_epsilon(nearLevelAllocatedSourceTail sourceHead) < eta`.

The finite source head must lie in the existing physical allocation, as in
`P2NSRSFiniteSourceHeadRefinement`; the complement outside that allocation is
already handled separately by the derived residual-gap theorem. Per-cell
limits only give uniformity over a fixed finite head, and cannot exchange
this finite-head choice with the small-noise limit. An estimate for
`epsilon >= a > 0` from prior mass would be valid but would not address the
displayed target, so no such extra branch was opened here.

## Next executable blueprint, not yet implemented

1. On the same owned inverse rectangle, identify the tangent base map
   `t |-> Xi(p0.fst,t)` with the literal local stratum and prove its intrinsic
   Hausdorff area formula. Compute its tangential Jacobian together with the
   normal derivative Gram; the result must identify the coordinate
   coefficient, including `h(eRaw)`, with the live `data.normalGram` density.
   This is a concrete local theorem to prove before a global tail interface.
2. Construct a justified base projection or charge redistribution for the
   unchanged allocated ambient cells. Record where each projected base lies
   and prove a bounded overlap/measure accounting theorem. Do not identify
   its projected base with the cell's own zero slice without proof.
3. Retain the actual Gaussian weight while deriving the tube estimate and
   compare its radius/remainder/normal-scale losses with the existing
   `closedGridDerivedIntrinsicGqIntegrand`. The crude source bound discarded
   that weight via `gaussianWeight <= 1`; summing that bound is not a
   substitute for this weighted estimate.
4. Only after that derived geometry-to-measure estimate, use the existing
   finite stratum cores and source heads to obtain the displayed uniform
   tail statement. No supplied summable chart envelope or desired mass bound
   should become an assumption of the promoted result.

The older global blocker blueprint's wording that `normalGram` still needs
identification with a derivative-defined scalar is now too broad:
`P2NSRSFibreSkeleton.normalGram` is already defined from the actual derivative
normal restriction, and its fixed-rank continuity has been proved. What is
still missing here is the nonlinear tangent Hausdorff/COV coefficient
identity and its use in actual ambient charge transport. The older file was
left unchanged to respect ownership of integration/planning artifacts.
