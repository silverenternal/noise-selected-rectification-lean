# G1-2 allocation-to-rectangle redistribution blueprint

Status: **in progress; no global bridge theorem is claimed.**

## Exact target

Let `A_n(epsilon)` be the existing disjoint canonical near-level physical
allocation and let `R_j` be F-derived local rectangles obtained from the
physical-to-slice-charge prelude. The required new result is not a pointwise
majorant. It must construct measurable pieces `A_{n,j}(epsilon)` satisfying

```text
A_n(epsilon) = disjoint union_j A_{n,j}(epsilon)       a.e.,
A_{n,j}(epsilon) subset R_j,
sum_{n,j} charge_{n,j} <= C * integral_zeroFibre G_q dH,
integral_{A_{n,j}(epsilon)} likelihood
  <= C_j epsilon^rank_j charge_{n,j}
```

with a coefficient accounting that is summable once across all `n,j`. The
last inequality must retain the actual normal-Jacobian and Gaussian-prior
terms. It cannot reuse one stratum charge for infinitely many descendants.

## Atomic dependency DAG

```text
F-derived local rectangles and their slice charges [passed]
  -> countable measurable rectangle cover of each literal stratum [open]
  -> finite source-head allocation intersection and reassembly [passed]
  -> finite Borel allocation/rectangle refinement and reassembly [passed]
  -> same-radius compact/Borel local-rectangle geometry [passed]
  -> compact-core finite-cover extraction from local rectangle interiors [passed]
  -> finite restricted Borel reassembly inside `H ∩ ⋃ R_j` [passed]
  -> a.e. reassembly for the full countable charge-bearing refinement [open]
  -> relative normal-fibre COV on each piece [open]
  -> disjoint charge accounting bounded by literal G_q [open]
  -> existing canonical slice-charge tail transfer [passed]
```

The first and last nodes are `P2ActualPhysicalChargePrelude.lean` and
`P2NSRSCanonicalSliceTailTransfer.lean`. The intervening nodes are the
unproved G1-2/G2-2 bridge; this document does not add them as interfaces to
the NSR-S skeleton.

## Falsification gates

Reject a proposed proof if it does any of the following:

1. bounds an allocated cell by its own zero slice without proving that trace
   is nonempty; `P2NSRSEmptySliceDomination` identifies this failure mode;
2. assigns a full stratum charge to each countably many local rectangles;
3. replaces an ambient disjointification with an overlapping cover without an
   a.e. partition/reassembly identity;
4. uses square ambient COV as if it were a normal-fibre Hausdorff coarea
   formula; or
5. imposes a new atlas, summable sequence, tail bound, or posterior estimate
   as a primitive NSR-S field.

## Completed finite-head predecessor

`P2NSRSFiniteSourceHeadRefinement.lean` closes the finite-head bookkeeping
predecessor without adding a new allocation. For a literal finite head of
canonical sources it defines the intersection with the already-promoted
near-level allocation, its relative complement inside that allocation, proves
both Borel, proves the two sets disjoint, and proves their union is exactly
the original allocation. For an integrable observable it then proves the
corresponding exact set-integral reassembly. The checked evidence is
`G1_2_FINITE_SOURCE_HEAD_REASSEMBLY_EVIDENCE_20260914.md`.

This is deliberately only a finite source-head decomposition. It provides
neither a countable charge-bearing rectangle partition nor a normal-fibre
coarea estimate and cannot bound an ambient cell by its zero slice.

`P2NSRSFiniteSourceHeadRectangleRefinement.lean` additionally proves the
finite Borel rectangle refinement once a finite cover is supplied: it
disjointifies the rectangles inside the promoted source head, preserves each
piece's assigned rectangle, and reassembles the head exactly. Its evidence is
`G1_2_FINITE_SOURCE_HEAD_RECTANGLE_REFINEMENT_EVIDENCE_20260914.md`. The
finite cover is still a premise because the current local-rectangle API is
pointwise existential.

`P2ActualPhysicalChargePrelude.exists_actualPhysicalRectangle_eventually_mass_le_sliceCharge_with_chartGeometry`
exports the same-radius compact/Borel coordinate domain, chart target, inverse
agreement, and `C^1` evidence with the local charge estimate.
`P2ActualPhysicalRectangleCoreCover.lean` now derives an open physical
neighborhood at each literal base point and a finite compact/Borel
F-derived-rectangle cover of any compact subset of one literal stratum. See
`G1_2_COMPACT_CORE_PHYSICAL_RECTANGLE_FINITE_COVER_EVIDENCE_20260914.md`.
This closes the compact-core finite-selection node only; it cannot cover the
ambient allocation head from zero-fibre witnesses.

`G1_2_FINITE_CORE_RESTRICTED_REDISTRIBUTION_AUDIT_20260914.md` additionally
derives the finite Borel disjointification of
`nearLevelAllocatedSourceHead ∩ ⋃ R_j`. It covers the compact core and gives
rectangle containment for the restricted pieces, but cannot replace the full
source head in the exact reassembly: neither ambient coverage nor a null
omitted remainder is available. It also gives no section control or literal
charge accounting.

`P2NSRSFiniteSourceHeadRectangleRefinement
.finite_restricted_sourceHead_refines_to_disjoint_borel_rectangles` now
kernel-checks precisely that restricted Borel reassembly. Its equality is
literal and has no full-head cover premise; see
`G1_2_FINITE_RESTRICTED_SOURCE_HEAD_RECTANGLE_REFINEMENT_EVIDENCE_20260914.md`.

## Next admissible proof atom

`P2ProductSectionDomination.lean` now passes the generic product
section-domination inequality for one selected normal thickening. The
unconditional finite-head ambient-exhaustion route is **failed** by
`G1_2_AMBIENT_HEAD_FINITE_RECTANGLE_EXHAUSTION_AUDIT_20260914.md`: the passed
restricted reassembly cannot substitute for a full-head one. A later full
ambient redistribution requires a derived positive residual gap on the
omitted set (`G_H,R`) or an actual-measure null-complement theorem
(`AE_H,R`). The arbitrary-Borel relative coarea target is retired by the
empty-section counterexample in
`G2_2_RELATIVE_NORMAL_FIBRE_HAUSDORFF_COAREA_BLUEPRINT_20260914.md`.

The next admissible work must either derive `G_H,R` from a new compact ambient
localization theorem, prove `AE_H,R` with a separate complement estimate, or
retain the source-head/tail identity and bound the non-rectangle region by a
different valid mechanism. Without one of these, no coarea composition may
discard the omitted ambient set.
