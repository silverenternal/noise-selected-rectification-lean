# G1-2 affine floor-neighbourhood refinement audit

A local floor neighbourhood can be intersected with one anchored actual slice,
but that operation alone does not preserve global reassembly: the complement
of the intersection may still contain zero-fibre points.  To obtain a new
countable anchored allocation with every child inside its own floor domain,
the project needs a fresh countable cover/refinement theorem whose input is a
family of floor neighbourhoods and whose output simultaneously records:

1. each chosen centre lies in its floor neighbourhood;
2. the resulting disjointified ambient child remains inside that neighbourhood;
3. its zero-fibre restriction is the image of a measurable restricted tangent
   cell; and
4. these restrictions still cover the whole zero fibre.

The existing refined-window construction can disjointify a supplied open
`commonWindow` cover, but `ZeroFibreAnchoredSliceAllocation` stores only its
already chosen cells and tangent images.  It does not retain floor domains,
source-containment witnesses, or a restriction/pullback operation on tangent
cells.  Therefore it cannot be post-processed to prove the required
per-child floor containment.

For the affine sheet the rank locus is ambiently all of `Plane`, so the
relative neighbourhood returned by the local floor theorem has no
variable-rank obstruction.  The missing item is nevertheless real: there is
no registered theorem turning these particular floor neighbourhoods into the
`commonWindow` data plus exact restricted actual-slice images required by the
refined assembly.  A new allocation constructed from that data may be
possible, but it is not derivable from the existing anchored witness.

Even such a refined floor allocation would not carry a canonical index.  A
separate `AnchoredCanonicalSliceBridge` witness is needed.  Canonical
nonescape remains unavailable for the affine sheet, so the bridge cannot yet
be instantiated.  The finite common-tube countermodel remains a warning that
zero-fibre refinements must not be promoted to a normal-saturated near-level
reassembly without additional data.

No affine charge conclusion is claimed.

## Minimal floor-refined interface (2026-09-23)

`G1_2FloorRefinedAnchoredSliceAllocation20260923.lean` now defines
`FloorRefinedAnchoredSliceAllocation`.  It packages an existing anchored
allocation with `floorDomain i` and the required containment of its exact
actual-zero-slice image.  The exported theorems prove per-child floor
containment, preserve exact zero-fibre reassembly, and preserve pairwise
physical-base disjointness.  It adds no canonical index, charge, density,
prior, or tube assertion.

No affine construction is claimed: producing this interface is precisely the
open floor-neighbourhood refinement problem described above.

## Affine local-floor constructor audit (2026-09-23, follow-up)

`G1_2AffineSheetFloorRefinedAllocation20260923.lean` adds the focused,
kernel-checked theorem `exists_affineSheet_open_floorDomain_at_zeroFibre`.
For every literal affine zero-fibre point and every `q`, it returns a positive
`c` and an **ambient open** set `V` containing that point with

```lean
∀ z ∈ V, c ≤ ENNReal.ofReal
  (closedGridDerivedIntrinsicGqIntegrand q affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 z)
```

The conversion from the relative neighbourhood supplied by
`exists_local_rankLocus_ennreal_density_floor_at_stratum_anchor` is valid:
`affineSheet_normalRank_eq_one` makes the rank locus `Set.univ`, and
`mem_nhds_iff` gives an open subset of its floor set. There is no remaining
local-topology or variable-rank obstruction for this sheet.

A literal `FloorRefinedAnchoredSliceAllocation` still cannot be built from the
registered APIs. The exact missing constructor is
`exists_refined_actualSlice_zeroFibre_area_assembly_of_common_normalRank` in a
version that **takes** a caller-selected
`commonWindow : zeroFibre → Set Plane`, rather than returning an existentially
chosen one, and returns exact cells with

```lean
actualZeroSlice ... '' cell i ⊆ commonWindow (centers i).
```

The current theorem returns existential `commonWindow`, centres, measurable
restricted tangent cells and exact slice-image identities, but gives no
containment between its chosen windows and independently selected floor windows.
The enumerated floor-window cover does give
`disjointifyCover U i ⊆ V (centers i)`, but has no exact tangent-cell/slice-image
output. This is a quantifier/API gap, not a failure of the affine local floor.

No floor-refined affine allocation, canonical bridge, charge, or tube claim is
made. The next admissible atom is the parameterized area-assembly constructor,
retaining countable cover, Borel disjointification, measurable tangent cells,
and exact actual-slice equality.

### Focused replay

```text
lake env lean Research/NoiseSelectedRectification/G1_2AffineSheetFloorRefinedAllocation20260923.lean
```

passed on 2026-09-23. The two `#print axioms` reports contain only standard
`propext`, `Classical.choice`, and `Quot.sound`; the file has no `sorry` or
`sorryAx`.

## Parameterized constructor closure (2026-09-24)

The exact constructor named above is now registered in
`P2NSRSParameterizedCommonWindowAreaAssembly20260923.lean`.  It accepts the
caller-selected open `commonWindow`, internally intersects it with each
certified local actual-slice ball, and returns Borel disjoint ambient cells,
measurable restricted tangent cells, exact image/reassembly identities, and
per-child image containment in the caller window.  This is a valid global
refinement because the cells are constructed from the smaller cover; it is
not a post-hoc intersection of an old allocation.

`G1_2AffineSheetParameterizedFloorAllocation20260923.lean` instantiates that
constructor with the affine sheet's selected ambient-open local floor domains.
Thus a literal `FloorRefinedAnchoredSliceAllocation` with one positive floor
per child and the original normal-Gram area reassembly is now proved for each
fixed `q`.  The remaining canonical bridge, dimension alignment, charge, and
tube boundaries stated above remain unchanged.
