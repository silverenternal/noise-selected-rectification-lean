# Blueprint: the real affine canonical first child is locally anchored

## Statement

For the existing `nearLevelCanonicalAllocatedStratumSlice` construction,
specialized to the affine sheet, let `x₀` be the literal canonical source
base exported by allocation index `0`.  Prove

```text
affineCanonicalChild hnonescape hne 0
  ∈ 𝒩[affineSheetNSRSSkeleton.zeroFibre] x₀.
```

The child, source, index, nonescape witness, and base must be the existing
definitions.  No new cover and no inference from union coverage is allowed.

The prescribed-centre producer required after that local theorem has the
following exact contract:

```lean
theorem exists_affineCommonWindowRetainedAllocation_center_zero
    (q : ℕ) (x₀ : affineSheetNSRSSkeleton.zeroFibre) :
    ∃ R : AffineCommonWindowRetainedAllocation q,
      R.A.allocation.anchored.center 0 = x₀
```

This theorem constructs a new `R`.  Its conclusion is not an equality between
`x₀` and the centre of any independently existing retained allocation.

Typing the literal canonical base as a zero-fibre point then gives the exact
aligned local contract:

```lean
theorem exists_affineCommonWindowRetainedAllocation_firstCanonicalChild_local
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    ∃ R : AffineCommonWindowRetainedAllocation q,
      R.A.allocation.anchored.center 0 =
          affineCanonicalFirstZeroFibreBase hnonescape hne ∧
      affineCanonicalChild hnonescape hne 0 ∈
        nhdsWithin (R.A.allocation.anchored.center 0 : Plane)
          affineSheetNSRSSkeleton.zeroFibre
```

Finally, specialize the retained-allocation area closure to this same newly
constructed `R`, anchored label `0`, and canonical child `0`:

```lean
theorem exists_aligned_labelZero_firstCanonicalChild_areaCertificate
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership) :
    ∃ R : AffineCommonWindowRetainedAllocation q,
      ∃ r c δ : ℝ,
        AffineSelectedSquareCommonCertifiedWindow R.A 0
          (R.commonInverseWindow 0)
          (Classical.choice
            (exists_affineAnchoredCertifiedAreaWindow R.A 0)) r c δ ∧
        AffineSameCrossImageAreaCertificate R.A hnonescape
          affineSheet_zeroFibre_nonempty
          (affineSquareAmbientPullback
            (affineSheetGlobalProductCoordinate
              (R.A.allocation.anchored.center 0 : Plane)) δ) 0 0
```

The two conjuncts in the final contract must share the literal `R.A`, anchored
index `0`, returned `δ`, and centre
`R.A.allocation.anchored.center 0`.  The certificate's final index is the
literal canonical index `0`.

## Predecessors

- `P2NSRSNearLevelFrozenGramInterface` exports the exact source index, label,
  and base already used by each promoted canonical allocation cell.
- `G1_2AffineJointCanonicalChildBridge20260924` names the literal affine
  canonical children.
- `P2NSRSCountableOwnershipCover.disjointifyCover` has a definitionally
  special first cell: no earlier source is removed at index `0`.
- `G1_2RefinedSourceWindowCountableAllocation20260921` supplies the old
  enumerated refined-source cover that is prepended by the prescribed-centre
  middleware.
- `G2_2AffineCommonWindowRetainedAllocation20260924` supplies
  `AffineCommonWindowRetainedAllocation`, including the first-cell
  neighbourhood, common inverse windows, and area reassembly fields that must
  all be rebuilt from the front-loaded enumeration.
- `G2_2AffineRetainedAllocationAreaClosure20260924` supplies
  `AffineCommonWindowRetainedAllocation.exists_labelZero_areaCertificate`.
  Its `P`, centre, anchored index, canonical index, selected cell, and
  nonescape witness must be instantiated literally by the aligned producer;
  none may be transported from a different allocation.

## Atomic proof

1. Unfold the child at index `0`.
2. Rewrite the allocated physical cell with `disjointifyCover U 0 = U 0`.
3. Rewrite the allocation source as the exact canonical source of its exported
   index.
4. Use the reciprocal-grid source theorem to prove that its exported base lies
   in this open source.
5. In the affine `Unit` skeleton, identify the exported labelled stratum with
   the literal zero fibre.
6. Conclude that `source ∩ zeroFibre` is a relative neighbourhood of the
   same base.
7. Prove the minimal allocation middleware needed to align an independently
   constructed anchored cover: any prescribed zero-fibre point can be placed
   at enumeration index `0` by prepending it to an existing countable cover.
   Re-run disjointification on this front-loaded family and retain all Borel,
   disjointness, coverage, and parent-source containment conclusions.
8. From that new enumeration, rebuild the tangent cells, exact slice-image
   equalities, floor allocation, continuous allocation, area reassembly,
   first-cell neighbourhood, and common inverse windows.  Package them as a
   new `AffineCommonWindowRetainedAllocation q` whose centre at index zero is
   the caller's prescribed `x₀`.
9. Prescribe `x₀ := affineCanonicalFirstZeroFibreBase hnonescape hne`.  Rewrite
   the neighbourhood theorem only by the centre equality returned with this
   same new `R`; do not appeal to proof irrelevance or to an old allocation.
10. Apply
    `AffineCommonWindowRetainedAllocation.exists_labelZero_areaCertificate`
    once to this `R`, with `k := 0` and the just-established relative
    neighbourhood.  Return the `r`, `c`, `δ`, certified window, and
    same-cross-image certificate from that single call without changing their
    allocation, cell, centre, or indices.

## Failure gate

This result does not identify the independently chosen label-zero centre of an
anchored allocation with `x₀`.  Such an identification needs a prescribed-centre
anchored producer or an equality proof.  The theorem must not claim a bridge
for an arbitrary existing anchored allocation.

The prescribed-centre theorem proves existence of a newly rebuilt allocation;
it does not mutate, refine, or identify the allocation returned by the older
unconstrained producer.  The aligned local theorem concerns only canonical
child zero and anchored label zero for that existentially returned allocation.

The final area-certificate theorem proves containment and the retained area
formula for one sufficiently shrunk selected base footprint.  It does not
prove that the whole first anchored ambient cell or tangent cell equals, or is
contained in, canonical child zero.  It does not give an
`AnchoredCanonicalSliceBridge` for every allocation or every index, and it
does not supply density, normal-weight, tail, posterior, or whole-fibre
conclusions.  The explicit centre equality is used to construct the local
premise; it is not exported as a conjunct of the final area-certificate
statement.

## Promotion check

Promotion requires a fresh focused Lean replay of
`G2_2AffineCanonicalFirstChildNeighborhood20260924.lean`, its upstream
retained-area closure, and the immediate certificate consumer, together with
the target file's `#print axioms` output.  The semantic audit must separately
verify literal sharing of `R.A`, `cell`, `i`, `k`, and `center`; compilation
alone is not evidence of that object identity.
