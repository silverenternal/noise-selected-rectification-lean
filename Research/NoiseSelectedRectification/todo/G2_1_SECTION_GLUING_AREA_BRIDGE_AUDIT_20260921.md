# G2-1 section-gluing / physical-area bridge audit (2026-09-21)

## Result

No additional Lean composition theorem was registered.  The proposed
composition has already reached its strongest sound conclusion in
`P2NSRSCountableVariableActualZeroSliceAreaAssembly.lean`:
`exists_countable_variableActualZeroSlice_physicalBase_area_assembly_of_zeroFibre_restrictions`
proves the exact countable Hausdorff/normal-Gram sum once every index has the
literal equality

```text
nearLevelAllocatedRectanglePiece ... rectangle i ∩ data.zeroFibre
  = actualZeroSlice data hclean (x i) '' tangentCell i.
```

The recently added
`G1_2CountableMeasurableSectionGluing20260921.gluedSection` cannot derive
that equality.  Its domain is merely `allocationUnion A`, its codomain is an
arbitrary measurable type `T`, and its conclusion is only measurability,
together with transport of an explicitly supplied pointwise relation.  It
contains neither a map into the varying tangent kernels, nor a theorem that
its graph is the actual-zero-slice inverse graph, nor the two inclusions that
would prove the displayed image equality.  Adding the gluing hypotheses to
the existing area theorem would therefore be a logically redundant wrapper,
not a new G2-1 bridge.

## Minimal missing theorem

For each allocated rectangle, the next geometric theorem must construct (or
otherwise establish) all data needed for the already checked variable-chart
assembly:

1. an owner `alpha i`, source `x i : data.stratum (alpha i)`, Borel tangent
   set `tangentCell i`, and a local chart radius;
2. containment of that tangent set in the applicable actual-slice area window;
3. the two set inclusions, equivalently the literal equality
   `allocatedPiece i ∩ data.zeroFibre = actualZeroSlice ... '' tangentCell i`.

A measurable global selector may subsequently package chosen inverse-chart
coordinates, but cannot replace item 3: measurability does not imply image
surjectivity onto the allocated zero-fibre restriction.  The existing
zero-fibre restriction identity identifies the physical base with that
restriction; it does not supply the missing slice-image realization.

Thus the remaining G2-1 obligation is the NSR-S geometric
allocated-zero-fibre-to-actual-slice realization, with local Borel-window
certificates.  G1-2 and G2-1 stay `in_progress`.

## Reproduction

The focused interface audit was checked with:

```sh
lake env lean /tmp/G2SectionAreaBridgeAudit.lean
lake env lean Research/NoiseSelectedRectification/G1_2CountableMeasurableSectionGluing20260921.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSAllocatedPieceZeroFibreRestriction.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSCountableVariableActualZeroSliceAreaAssembly.lean
```

All commands completed successfully.  The replayed declarations report only
`propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.
