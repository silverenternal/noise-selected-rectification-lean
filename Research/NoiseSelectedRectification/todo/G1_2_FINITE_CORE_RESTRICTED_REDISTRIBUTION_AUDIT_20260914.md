# G1-2 finite-core restricted redistribution audit

Date: 2026-09-14

Status: **a restricted finite Borel redistribution is derivable; it does not
reassemble the ambient source head and does not provide charge accounting.**
This is a boundary audit, not a new G1-2/G2-2 closure claim and not a ledger
update.

## Inputs checked

Let

```text
H = nearLevelAllocatedSourceHead data hclean howner hnonescape hne head.
```

The following current declarations provide the exact chain for a compact
literal-stratum core `K` selected together with its finite canonical source
head.

1. `P2NSRSIntrinsicGqBudgetHead.exists_compact_stratum_core_and_finset_canonical_source_head`
   gives `K subset stratum alpha`, compactness, and
   `K subset canonicalSourceHeadRegion(head)`.
2. `P2NSRSIntrinsicGqBudgetHead.stratum_subset_zeroFibre`, followed by
   `P2NSRSNearLevelPhysicalAllocation.zeroFibre_subset_nearLevelCanonicalAllocatedRegion`,
   gives `K subset nearLevelCanonicalAllocatedRegion`.
3. Unfolding `nearLevelAllocatedSourceHead` therefore gives the checked
   consequence `K subset H`.
4. `P2ActualPhysicalRectangleCoreCover
   .exists_finset_actualPhysicalChargeRectangles_cover_compact_stratum_core`
   gives a finite `t : Finset K` and compact Borel F-derived physical
   rectangles `R y` such that `K subset union_(y in t) R y`.

The fourth item is a finite cover of the literal core, indexed by points of
the core. It is not a cover theorem for `H`.

## Valid finite construction

Put

```text
U = union_(y in t) R y,
B = H intersect U.
```

`H` is Borel by
`P2NSRSFiniteSourceHeadRefinement.measurableSet_nearLevelAllocatedSourceHead`.
Each `R y` is Borel by the compact-core cover theorem, hence so are `U` and
`B`.  The preceding inclusions immediately give

```text
K subset B subset H,
B subset U.
```

Choose any duplicate-free enumeration `y_0, ..., y_(N-1)` of `t` and define

```text
P_j = H intersect (R y_j \\ union_(i < j) R y_i),       j < N.
```

with `P_j = empty` for `j >= N`. Equivalently these are the existing
`disjointifyCover` pieces restricted to `H`. Elementary set algebra gives

```text
P_j is Borel,
P_j subset R y_j,
P_j are pairwise disjoint,
B = union_(j < N) P_j,
K subset union_(j < N) P_j.
```

Thus a finite, measurable, rectangle-owned redistribution of the **restricted
core neighbourhood** `B` is available now. This is compatible with the
existing `P2NSRSFiniteSourceHeadRectangleRefinement` bookkeeping theorem,
whose proof performs precisely this disjointification once its stronger
head-cover premise is supplied. A small packaging lemma could expose the
displayed restricted equality, but it would add no analytic information.

## Why this does not redistribute the allocation head

The required global identity is

```text
H = union_(j < N) P_j,
```

whereas the available identity is only `B = union P_j`. The gap is
`H \\ U`. No current theorem states either

```text
H subset U
```

or the weaker measure statement

```text
mu (H \\ U) = 0.
```

Nor could either conclusion follow from the compact-core cover alone. The
logical implication is already false for Borel sets in `R`:

```text
K = {0},                 H = (-2, 2),
R_0 = [-1/4, 1/4].
```

Then `K subset R_0`, but `3/2 in H` and `3/2 notin R_0`. Under Lebesgue
measure the omitted set `H \\ R_0` also has positive measure. This is the
same type distinction in the project: a zero-fibre compact core is covered
by rectangles selected at zero-fibre bases, while `H` is an ambient,
near-level allocation intersected with open source regions. The allocation
API proves only that the zero fibre is contained in it; it never identifies
the allocation with the zero fibre or makes its off-fibre remainder null.

Consequently the finite restricted pieces cannot be inserted into
`nearLevelCanonicalAllocatedRegion_eq_sourceHead_union_sourceTail` in place
of `H`: doing so would silently discard `H \\ B` and invalidate the exact
integral reassembly.

## Charge and section boundary

Even on `B`, the construction above supplies containment in a rectangle but
does not supply the selected tangent-base section equality or the single-use
literal charge inequality needed by G2-2. Intersecting an ambient allocated
head with a product rectangle can leave arbitrary normal sections. The
empty-base-section counterexample in
`G2_2_RELATIVE_NORMAL_FIBRE_HAUSDORFF_COAREA_BLUEPRINT_20260914.md` still
applies to any attempted bound based only on Borelness and rectangle
containment.

The next substantive construction must therefore do both of the following:

1. replace `H` by a deliberately defined restricted region together with a
   separately controlled residual, or prove an ambient exhaustion/a.e. cover
   by local rectangles; and
2. derive section-controlled pieces and prove that their base charges are
   used once, rather than charging each descendant by an entire stratum.

Until those facts are derived, the finite restricted construction is useful
only as topology and measurable bookkeeping. It does not close G1-2, G2-1,
or G2-2 and gives no posterior, coarea, or tail conclusion.

## Verification anchors

The declaration names above are in:

```text
P2NSRSIntrinsicGqBudgetHead.lean
P2NSRSNearLevelPhysicalAllocation.lean
P2NSRSFiniteSourceHeadRefinement.lean
P2ActualPhysicalRectangleCoreCover.lean
```

The compact rectangle cover was independently built and trusted-boundary
audited in `G1_2_COMPACT_CORE_PHYSICAL_RECTANGLE_FINITE_COVER_EVIDENCE_20260914.md`.
The source-head reassembly and its explicit cover precondition are recorded
in `G1_2_FINITE_SOURCE_HEAD_RECTANGLE_REFINEMENT_EVIDENCE_20260914.md`.
