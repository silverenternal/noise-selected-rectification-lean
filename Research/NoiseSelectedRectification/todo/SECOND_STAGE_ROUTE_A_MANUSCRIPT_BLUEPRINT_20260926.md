# Second-stage Route-A theorem alignment (2026-09-26)

## Status

This is a second-stage manuscript blueprint, not a submission theorem. Its
current formal endpoint is
`P2N3RouteAFinalCertifiedPosteriorTheorem20260926.routeA_conditional_final_certified_posterior`.
The exact Lean statement is authoritative. Its two conclusions are independent:
the physical tail estimate is not used to derive the BL conclusion.

## Exact current theorem

Let `Source` be measurable, `X` a Borel pseudometric space, `A` an arbitrary
parameter type, and cells indexed by `ℕ`. The theorem requires:

1. Measurable embeddings `f i : Source → X`; target measures
   `ν a i ≤ C • Measure.map (f i) μ` for every `a,i`; and `C ≠ ∞`.
2. Measurable source sets `E a i ⊆ cell i`; a nonnegative source majorant
   with finite budget `∑' i, ∫⁻ majorant i ∂μ.restrict (cell i) ≠ ∞`.
3. Three measurable, nonnegative target observables `q₁,q₂,q₃` whose
   pullbacks are each bounded by that majorant almost everywhere under
   `μ.restrict (E a i)`.
4. A chosen positive tolerance `δ : ℝ≥0∞`.
5. Separately supplied measures `law ε` and `limitLaw`, real-valued
   `cellValue test i ε` and `cellLimit test i`, and fixed-cell convergence
   `hcell` for every unit bounded Lipschitz test.
6. **Caller premise `htail`:** for every unit bounded Lipschitz test and
   positive real tolerance, some finite head approximates both the
   `law ε` integral eventually and the `limitLaw` integral by the
   corresponding finite sums of `cellValue` and `cellLimit`.

It concludes that one finite head makes the sum of all three physical image
integrals over omitted indices less than `δ`, uniformly in `a`, and that
`BoundedLipschitzConverges law limitLaw`. The first conclusion consumes
premises 1–4 via `N2N3RouteACommonMajorant20260926`; the second consumes
only `hcell` and `htail` via
`P2N3CommonCellObservableBLAssembly20260926`. No formal bridge from the
first conclusion to `htail` exists in this declaration.

The theorem neither requires disjoint cells nor identifies `ν` as
Hausdorff/coarea measure. It does not assert that `law` is the literal NSR
posterior or construct `limitLaw = Λ/Z`. There is no actual
numerator/denominator, complement/cemetery, or denominator positivity
premise or conclusion. `BoundedLipschitzConverges` means convergence of
integrals for unit bounded Lipschitz tests; it does not assert a separate
bounded-Lipschitz metric estimate or probability normalization.

## Missing bridge to the intended actual-posterior theorem

A future theorem must instantiate `law ε` with the literal NSR posterior
and `limitLaw` with a normalized candidate law; prove their measure and
normalization properties; derive `hcell` from physical normal-coordinate
limits; and derive the exact `htail` premise from image-tail bounds **plus**
countable ownership/reassembly, complement/cemetery control, cross-cell
exclusion, and a positive denominator floor. The three `qⱼ` must be
identified with the actual evidence/observable terms used in that bridge.
These are open producer obligations, not conclusions of the named theorem.

Existing image-domination, certified-cell ratio, actual-posterior assembly,
and certified BL modules are relevant consumers. Listing them does not
discharge this bridge. The physical tail result is an `ℝ≥0∞` integral
bound, while `htail` compares real-valued whole-law integrals to finite
cell sums.

The literal N2 promoted cell `A_n` is physical, while its selected chart
image `Φ_n '' A_n` consists of coordinate values. The correct inverse-chart
identity is now proved: the selected topological inverse `Ψ_n` maps that
coordinate image exactly onto `A_n`. A new Lean theorem now proves the exact
**whole-cell Gaussian likelihood COV** using `Ψ_n` and the reciprocal of the
live selected square-chart determinant. It needs neither the separately
defined Euclidean local inverse `Xi_n` nor a refined allocation. The next
producer is an epsilon-uniform normal-coordinate/`G_q` majorant for this
actual inverse-Jacobian integral. The alternative `Xi_n` route has only a
germ agreement and a conditional whole-cell image theorem; its extra
coordinate-window containment is unnecessary on the direct `Ψ_n` route.

The earlier comparison of `A_n` with `Φ_n '' A_n` is a valid set identity but
mixes physical and coordinate interpretations. A conditional COV-plus-gap
composition remains kernel-checked. It is not the active shortest route:
`N2WithinCellAffineGap20260926` finds, under the stated affine near-level
nonescape witness, an actual zero-residual point in some
`A_n \ (Φ_n '' A_n)`, contradicting any uniform positive squared-energy
barrier on those sets. The inverse-chart identity avoids that artificial gap.

The N1 pure-dimensional `G_q` estimate and finite certified-mass head are
already proved under their stated hypotheses, but use a zero-fibre-anchored
allocation constructed independently of the N2 near-level promoted ambient
allocation. A genuine common exact-fibre refinement now reassembles every
N1 intrinsic `G_q` charge over N2 cross-cells with matching owners. This
does not assign N1 off-fibre normal mass to the actual N2 posterior cells.
The active N1 rescaled normal tube now has an exact partition into N2 child
preimages and a genuine off-allocation cemetery; quantitative incidence,
cemetery control, and epsilon-uniform charge bound remain open. An
F-derived positive rectangle gives an eventual actual-cell evidence floor
once its selected rectangle is proved to lie inside one promoted cell; this
containment and the full-cell limit remain open. The normalized same-cell
posterior comparison and literal head/complement identity are downstream
consumers, not substitutes for these missing bounds.

## Promotion gate

The current claim must use the exact conditional formulation above. A
stronger actual-posterior theorem needs the literal-law bridge and caller
certificates instantiated, a registered and replayed Lean declaration, and
a comparator/source audit against that precise statement. Generic
Hausdorff/coarea transport, epsilon-dependent physical domination,
fixed-cell limits, and N6 remain open. Historical novelty and journal
readiness are not established here.
