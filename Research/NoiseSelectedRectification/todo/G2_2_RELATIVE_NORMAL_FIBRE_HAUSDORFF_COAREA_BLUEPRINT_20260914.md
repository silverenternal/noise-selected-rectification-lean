# G2-2 relative normal-fibre/Hausdorff restriction blueprint

Date: 2026-09-14

Status: **blueprint only; the arbitrary-Borel allocated-cell inequality is
false without a section-control/redistribution premise.**  No Lean interface,
axiom, parent-gate update, or ledger edit is introduced by this record.

## Exact checked boundary

For a canonical owned COV source based at `x`, write

```text
A = (fderiv R data.forward x).toLinearMap.range
T = (fderiv R (derivativeRangeResidual data.forward x) x).toLinearMap.ker
a0 = derivativeRangeProjection (fderiv R data.forward x) (data.forward x).
```

The current code has the following separate facts.

| available declaration | exact output | missing output |
| --- | --- | --- |
| `P2NSRSCanonicalBorelSubcellCOV.integralOn_canonicalOwnedCOVCellChart_image_eq_integralOn_actualDerivative_of_subset` | full-dimensional square COV for any Borel physical subcell | inverse-Jacobian physical mass formula in product coordinates; no Hausdorff slice |
| `P2NSRSCanonicalNormalTangentSections.measurableSet_canonicalOwnedCoordinateSubcell` and `...TangentSection` | Borel product pullback `Bhat` and every Borel section `Bhat_a` | no comparison between `Bhat_a` and `Bhat_a0` |
| `P2NSRSCanonicalSubcellFubini.integralOn_productSubcell_eq_iterated_sections` | raw product Fubini after an explicit `IntegrableOn` premise | no nonlinear likelihood/Jacobian envelope and no evaluation at `a0` |
| `P2NSRSCanonicalNormalTangentSections.mem_base_canonicalOwnedTangentSection_iff` | the base section recognizes exactly the literal `forward = target` trace | no Hausdorff-area transport for that trace |
| `P2ActualBochnerSliceArea.exists_owned_actualZeroSlice_bochner_area` | exact weighted Hausdorff area formula on a small **chosen tangent ball** | no arbitrary canonical allocated Borel subcell |
| `P2ActualPhysicalChargePrelude.exists_actualPhysicalRectangle_eventually_mass_le_sliceCharge_with_chartGeometry` | eventual mass-to-Hausdorff-charge bound for one F-derived compact normal x tangent rectangle | no measurable redistribution of an allocated cell into those rectangles |

Mathlib additionally supplies
`AffineSubspace.euclideanHausdorffMeasure_eq_lintegral` in
`Mathlib/Geometry/Euclidean/Volume/Measure.lean`.  It is an exact linear
orthogonal-slice formula for a measurable ambient set.  It can support a
future linear-coordinate step, but it does not prove a nonlinear chart
change-of-variables, identify the chart determinant with a normal Gram, or
transport the Gaussian/prior density to the literal NSR-S Hausdorff slice.
Its direct use therefore does not close G2-2.

The Euclidean `WithLp` transport is already volume preserving in
`P2NSRSEuclideanProductCoordinate.measurePreserving_withLpProd_toLp` and
`...ofLp`.  The raw canonical ambientization is a general continuous linear
equivalence, however, so its Haar/determinant scaling must remain explicit;
it must not be silently treated as a product-volume isometry.

## Falsification test that every proposed theorem must pass

The following finite-dimensional Borel model falsifies the desired statement
when it is quantified over an arbitrary Borel product subcell.

```text
A = R, T = R, a0 = 0,
R = [-3, 3] x [-1, 1],
Bhat = [1, 2] x [0, 1],
G_epsilon(a,t) = exp(-a^2 / (2 epsilon^2)).
```

`Bhat` is Borel and contained in the same local rectangle, but

```text
Bhat_a0 = {t | (0,t) in Bhat} = empty.
```

For every `epsilon > 0`, its physical/product Gaussian mass is strictly
positive, while every literal Hausdorff charge of its base section is zero.
Thus no finite `C` can prove

```text
epsilon^(-q) * mass(Bhat, epsilon)
  <= C * charge(Bhat_a0).
```

The epsilon-dependent variant
`Bhat_epsilon = [epsilon, 2 * epsilon] x [0,1]` has the same empty base
section and also has strictly positive rescaled normal mass.  Near-level
localization alone consequently does not repair the quantifier error.

This is the coordinate form of the checked project theorem
`P2NSRSEmptySliceDomination.no_ownSlice_domination_of_empty_slice`.  A Lean
regression test for any future generalization should instantiate its proposed
premises with a Borel allocated/subcell whose named base section is `empty`,
then derive the contradiction from that theorem rather than relying on an
informal picture.  A theorem that accepts this test's hypotheses is false.

## Minimal valid target: section-controlled normal thickening

The smallest useful relative statement needs more than Borelness.  Let
`Bhat : Set (A x T)` be the coordinate pullback, let `N : Set A` be a Borel
normal window containing `a0`, and let `T0 : Set T` be a Borel base tangent
set.  The essential additional premise is

```text
hsection : forall a in N, {t | (a,t) in Bhat} subset T0
hbase    : T0 = {t | (a0,t) in Bhat}
hB       : Bhat subset (N x T0).
```

`hsection` is the non-negotiable condition excluded by the counterexample.
It is satisfied by a literal rectangle `N x T0`, and by a measurable subset
of such a rectangle only when all normal sections are demonstrably dominated
by the one selected base set.  It is not implied by Borelness, COV
injectivity, source containment, near-level membership, or disjointification.

For a nonnegative coordinate density `W_epsilon`, the first Lean-facing
measure atom should have this shape (with ENNReal or nonnegative real
integrals chosen consistently with its caller):

```lean
theorem lintegral_normalThickening_le_baseSection
    (hB : MeasurableSet Bhat) (hN : MeasurableSet N) (hT0 : MeasurableSet T0)
    (hsub : Bhat subset (N x T0))
    (hsection : forall a in N, {t | (a, t) in Bhat} subset T0)
    (W : A -> T -> ENNReal)
    (hW_nonneg : forall a t, 0 <= W a t)
    (henvelope : forall a in N, forall t in T0,
      W a t <= normalEnvelope_epsilon a * baseWeight t)
    (hnormal : integral of normalEnvelope_epsilon over N <= K * epsilon^q) :
    integral of W over Bhat <= K * epsilon^q * integral of baseWeight over T0
```

The exact theorem can be proved from the existing product Fubini theorem
after adding the standard nonnegative `lintegral` counterpart, or from the
existing real-integral theorem after retaining explicit integrability of the
two envelope factors.  The proposed atom has no NSR-S geometry in its
assumptions and must not mention `sliceCharge`; it is only the valid
section-domination calculation.

## Geometric bridge required before that atom applies

To use the preceding measure lemma for physical mass, prove the following
four facts for each selected rectangle piece, in this order.

1. **Product representation.** Produce an F-derived Euclidean inverse chart
   `Xi`, a Borel compact normal window `N`, and a Borel tangent set `T0` such
   that the physical piece is exactly `Xi '' C` for a Borel
   `C subset WithLp.ofLp ⁻¹' (N x T0)`.  The current local rectangle theorem
   supplies this when `C` is the full rectangle; an arbitrary disjointified
   allocated cell supplies only a Borel pullback, not this representation.

2. **Section control.** Prove `C_a subset T0` for every normal `a` used in
   the normal integral and identify `C_a0 = T0`, or deliberately enlarge the
   piece to a full rectangle and charge that enlargement once.  This is where
   measurable redistribution, not coarea syntax, is required.  The finite
   reassembly atom may only be used after a finite disjoint family of such
   pieces is actually constructed.

3. **Physical COV and uniform envelope.** Use the actual inverse-chart COV
   plus `P2NSRSInverseCellProjectedGaussian` to retain the chart-Jacobian and
   Gaussian-prior multiplier.  Supply a compact-uniform bound for that
   multiplier and an integrable normal Gaussian envelope with the correct
   `epsilon^q` scaling.  Neither raw Fubini nor square COV supplies this
   envelope by itself.

4. **Literal Hausdorff identification.** Apply
   `P2ActualBochnerSliceArea.exists_owned_actualZeroSlice_bochner_area` on
   the *same* `T0`; then compare its `actualLiveSliceWeight` with the unique
   `closedGridDerivedIntrinsicGqIntegrand` on the labelled stratum.  The
   comparison must absorb all rectangle constants once into the literal
   `G_q` weight or prove a uniform coefficient.  Only then can the result be
   rewritten as the `sliceCharge` of a disjoint allocated slice.

The desired eventual theorem is therefore intentionally narrower than the
false arbitrary-Borel claim:

```text
for each redistributed piece P_j = Xi_j(C_j),
  C_j has a selected base tangent T_j and all its normal sections lie in T_j;
  physicalMass(P_j, epsilon) / epsilon^q
    <= K_j * literalGqHausdorffCharge(Xi_j({a0_j} x T_j)).
```

To feed `P2NSRSCanonicalSliceTailTransfer`, one additionally needs a finite
or countable disjoint reassembly with a **single-use** charge map:

```text
allocatedCell(n) = disjoint union_j P_(n,j)
sum_j K_(n,j) * charge(T_(n,j)) <= K * sliceCharge(n).
```

Without this final inequality, charging each descendant rectangle to the
whole parent stratum repeats intrinsic mass and is not tail usable.

## Concrete implementation sequence

1. **Passed.** `P2ProductSectionDomination.lean` kernel-checks the generic
   product `lintegral` section-domination lemma and its `A = R`, `T = R`
   empty-section boundary, without importing NSR-S allocation code. See
   `G2_2_PRODUCT_SECTION_DOMINATION_EVIDENCE_20260914.md`.
2. Add a local F-derived **full rectangle** restriction theorem by reusing
   `P2ActualPhysicalChargePrelude`; it should expose the exact base tangent
   charge and normal envelope, but make no claim for arbitrary Borel pieces.
3. Define a redistribution witness as data proved from the finite-cover
   construction: Borel piece domains, pairwise disjointness, exact union,
   source-to-rectangle containment, section control, and an explicit
   parent-charge inequality.  It must be derived, not stored as a field of
   `NSRSFibreSkeleton` or introduced as a bare hypothesis to a final theorem.
4. Compose the generic lemma, physical COV/envelope, and Bochner area formula
   only for a witness satisfying step 3.  Audit the result against
   `no_ownSlice_domination_of_empty_slice` before exposing it to canonical
   tail transfer.

## Disposition

`P2NSRSCanonicalBorelSubcellCOV`,
`P2NSRSCanonicalNormalTangentSections`, and
`P2NSRSCanonicalSubcellFubini` are reusable prerequisites, not a hidden
coarea theorem.  The immediate mathematical obstruction is the missing
section-controlled measurable redistribution from ambient allocated cells to
F-derived rectangles.  G1-2, G2-1, and G2-2 remain `in_progress`.
