# G1-2/G2-2 Lean interface reconciliation

Date: 2026-09-15

Status: **the unconditional arbitrary-Borel own-slice route is retired; no
new Lean declaration is admissible from the current interfaces.** This is a
Tao-style blueprint-to-interface reconciliation. It does not promote G1-2,
G2-1, or G2-2, and it does not alter the execution ledger.

## Target and existing dependency graph

The live G1-2/G2-2 requirement is a tail-usable estimate that charges ambient
allocated physical mass to a single-use literal Hausdorff `G_q` charge.  The
required nontrivial edge remains

```text
allocated physical Borel piece
  --(derived measurable redistribution with section control)-->
normal-window x selected tangent-base piece
  --(physical COV, normal envelope, Hausdorff identification)-->
one literal allocated slice charge.
```

The following predecessor atoms already exist and were rechecked.

| node | existing declaration | exact boundary |
| --- | --- | --- |
| allocation head/tail identity | `P2NSRSFiniteSourceHeadRefinement.integralOn_nearLevelCanonicalAllocatedRegion_eq_sourceHead_add_sourceTail` | partitions the existing allocation, but supplies no rectangle coverage or charge comparison |
| finite rectangle reassembly | `P2NSRSFiniteSourceHeadRectangleRefinement.finite_restricted_sourceHead_refines_to_disjoint_borel_rectangles` | reassembles only the part actually covered by supplied rectangles |
| a.e. ambient replacement | `P2NSRSAENullRectangleReplacement.sourceHead_setIntegral_eq_rectangleUnion_of_measure_diff_eq_zero` | requires the omitted ambient part to be null for the integration measure |
| valid normal/tangent estimate | `P2ProductSectionDomination.lintegral_sectionControlled_le_productEnvelope` | requires an explicit `B subset N x T0`; it does not derive that containment |
| false-target guard | `P2NSRSEmptySliceDomination.no_ownSlice_domination_of_empty_slice` | rules out an own-zero-slice bound for a positive-mass ambient cell with empty trace |
| countable tail bookkeeping | `P2NSRSCanonicalSliceTailTransfer.uniformTail_of_local_canonicalSliceCharge_bound` | needs the missing same-cell local charge bound as an explicit premise |
| Borel/COV prerequisites | `P2NSRSCanonicalBorelSubcellCOV` and `P2NSRSCanonicalSubcellFubini` | give ambient square COV and raw product Fubini, not relative Hausdorff coarea |

## Falsification and retirement decision

For `A=T=R`, base normal coordinate `a0=0`, and

```text
Bhat = [1,2] x [0,1],
G_epsilon(a,t) = exp(-a^2/(2 epsilon^2)),
```

the Borel subcell has positive mass for every positive `epsilon`, while its
base section `Bhat_a0` is empty.  Therefore no finite constant can establish

```text
epsilon^(-q) * mass(Bhat, epsilon) <= C * charge(Bhat_a0)
```

using only Borelness, source membership, a local square COV chart, or
near-level localization. The epsilon-moving variant
`[epsilon,2*epsilon] x [0,1]` has the same defect. This is not an unfinished
Lean hole: it is the formal failure mode captured by
`no_ownSlice_domination_of_empty_slice` and documented in
`G2_2_RELATIVE_NORMAL_FIBRE_HAUSDORFF_COAREA_BLUEPRINT_20260914.md`.

Accordingly, the following candidate is **retired** rather than added as an
axiom, a skeleton field, or a `sorry` declaration:

```text
For every allocated Borel cell, physicalMass(cell, epsilon)
is bounded by a constant times the charge of cell intersect zeroFibre.
```

The earlier finite-head ambient-exhaustion route is also not an unblocked
atom: a compact zero-fibre core or its rectangle cover does not make the
omitted ambient source-head region null or residual-gapped. The needed
replacement condition is explicitly represented by the existing a.e.-null
interface above.

## Smallest future Lean statement

The smallest mathematically valid analytic statement is already kernel-checked
in `P2ProductSectionDomination.lean`. A future NSR-S-specific theorem must
first **derive**, rather than assume in the final target, a redistribution
witness with all of the following data for every selected piece:

```text
1. a Borel coordinate domain Bhat and a selected Borel N x T0;
2. Bhat subset N x T0, hence every relevant normal section is in T0;
3. exact/a.e. disjoint reassembly of the physical allocation;
4. a single-use charge accounting inequality for the selected base pieces;
5. physical chart COV, normal Gaussian envelope, and literal Hausdorff
   identification on that same T0.
```

Only after items 1--5 are derived may a composition theorem feed
`uniformTail_of_local_canonicalSliceCharge_bound`. Adding an interface whose
sole new hypothesis is that witness would restate the missing bridge and
would not be an admissible advance under the project protocol.

## Reproducible Lean evidence

From `/home/hugo/codes/noise-selected-rectification-lean`, the following
fresh replays passed:

```sh
lake env lean Research/NoiseSelectedRectification/P2NSRSFiniteSourceHeadRefinement.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSFiniteSourceHeadRectangleRefinement.lean
lake env lean Research/NoiseSelectedRectification/P2ProductSectionDomination.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSEmptySliceDomination.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSCanonicalSliceTailTransfer.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSCanonicalBorelSubcellCOV.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSCanonicalSubcellFubini.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSAENullRectangleReplacement.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSAllocationBudgetBridge.lean
```

Each printed axiom report contains only `propext`, `Classical.choice`, and
`Quot.sound`. No new Lean source is added because the rechecked smallest
valid atom and the precise false-target guard are both already present.

## Non-claims

This record proves no relative nonlinear coarea formula, no physical
mass-to-slice-charge comparison, no countable redistribution, no G1-2/G2-2
parent theorem, and no NSR-S posterior result. Its contribution is the
evidence-backed retirement of one invalid formalization target and a precise
entry criterion for the next genuinely new atom.
