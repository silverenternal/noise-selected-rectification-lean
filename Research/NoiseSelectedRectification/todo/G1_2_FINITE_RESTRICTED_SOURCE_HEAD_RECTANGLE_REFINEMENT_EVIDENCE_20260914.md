# G1-2 finite restricted source-head rectangle refinement evidence

Date: 2026-09-14

Status: **passed as a finite Borel bookkeeping atom only.** This does not
close G1-2, G2-1, or G2-2.

## Checked declaration

`P2NSRSFiniteSourceHeadRectangleRefinement
.finite_restricted_sourceHead_refines_to_disjoint_borel_rectangles` takes a
canonical finite source head `H`, a Borel family `rectangle : Nat -> Set X`,
and a cutoff `N` such that `rectangle n = empty` for `N <= n`. It returns:

1. Borelness of every `H intersect disjointifyCover rectangle n`;
2. pairwise disjointness of those pieces;
3. containment of the `n`th piece in `rectangle n`;
4. emptiness of all pieces at indices `n >= N`; and
5. the literal reassembly

```text
H intersect (union_n rectangle n)
  = union_(n in Finset.range N) (H intersect disjointifyCover rectangle n).
```

The theorem uses no rectangle-cover assumption for `H`. Its proof rewrites
the rectangle union through the existing `iUnion_disjointifyCover_eq`, then
uses finite support to place the selected index in `Finset.range N`.

## Scope boundary

The left side is deliberately the restricted region, not `H`. Therefore this
atom cannot discard `H \\ (union_n rectangle n)`, cannot replace the source-head
term in the allocation reassembly, and supplies neither a slice charge nor a
relative coarea statement. The missing section-control and one-time charge
accounting conditions remain exactly those recorded in
`G1_2_FINITE_CORE_RESTRICTED_REDISTRIBUTION_AUDIT_20260914.md` and
`G2_2_RELATIVE_NORMAL_FIBRE_HAUSDORFF_COAREA_BLUEPRINT_20260914.md`.

## Verification

Source SHA-256 after the edit:

```text
9ccf394a837cb057bcc0afc24672275dde851f84dabebbbb7adce8f63dd9e76f
P2NSRSFiniteSourceHeadRectangleRefinement.lean
```

The declaration is listed in `scripts/NSRTrustedBoundary.lean`. The following
commands passed after registration:

```sh
lake build Research.NoiseSelectedRectification.P2NSRSFiniteSourceHeadRectangleRefinement
lake env lean scripts/NSRTrustedBoundary.lean
```

The module's `#print axioms` output lists only `propext`,
`Classical.choice`, and `Quot.sound` for the new declaration. The boundary
audit checked 11170 `VPSP` declarations.
