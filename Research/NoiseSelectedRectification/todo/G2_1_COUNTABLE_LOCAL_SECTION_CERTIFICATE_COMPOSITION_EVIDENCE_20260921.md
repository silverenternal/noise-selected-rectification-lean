# G2-1 countable local-section certificate composition (2026-09-21)

## Kernel-checked composition

`G2_1CountableLocalSectionCertificateComposition20260921.lean` registers
`exists_countable_commonNormalRank_area_assembly_of_two_sided_local_sections`.
For a countable Borel allocated-rectangle family with a common normal rank,
the theorem chooses a radius for each chart and proves the exact countable
normal-Gram Hausdorff-area formula for the canonical physical base.

For every allocated piece, callers provide only the operational local-section
family data:

```text
tangentCell i is Borel and bounded,
allocatedPiece i ⊆ actualZeroSlice (x i) '' tangentCell i,
actualZeroSlice (x i) '' tangentCell i ⊆ allocatedPiece i.
```

The theorem uses the forward inclusion and the established local actual-slice
zero-fibre containment to derive `allocatedPiece i ⊆ zeroFibre`.  It then
uses the reverse inclusion to derive internally

```text
canonicalOwnedPhysicalBase allocatedPiece i
  = actualZeroSlice (x i) '' tangentCell i.
```

It feeds that derived equality into the existing variable-chart,
common-normal-rank countable area assembly.  Thus it removes both the prior
caller-supplied raw physical-base/image equality and the independently stated
fibre-purity premise.  The `min` of the area and fibre-purity radii supplies
one compatible radius per countable cell.

## Why the new single-piece pullback theorem is not itself the direct input

`G1_2AllocatedLocalSectionImageRealization20260921.lean` is a stronger
single-piece local area/pullback theorem, but its image conclusion is

```text
actualZeroSlice '' (windowPreimage ∩ actualZeroSlice⁻¹' allocatedPiece)
  = allocatedPiece,
```

rather than `actualZeroSlice '' tangentCell = allocatedPiece` for an arbitrary
caller-selected tangent cell.  Its `hcell_ball` also asks for containment in
every positive-radius ball.  Consequently using that theorem directly to
instantiate the variable-cell assembly would silently change the chosen cell
and would be unsound as an interface claim.  This registered composition uses
the correct weaker two-sided local-section interface and its forward-purity
predecessor instead.

## Validation

```sh
lake build FlowAArchitectureProofs
lake env lean Research/NoiseSelectedRectification/G2_1CountableLocalSectionCertificateComposition20260921.lean
```

The focused theorem's printed closure contains only `propext`,
`Classical.choice`, and `Quot.sound`; it contains no `sorryAx` or custom axiom.
Project-wide boundary and coverage replay are recorded in the ledger.

## Scope

The two image inclusions remain geometric certificates.  Allocation,
ownership, Borelness, fixed rank, and countable disjointification do not
produce them.  This is a conditional G1-2 → G2-1 composition and does not
prove a general NSR-S allocation-to-slice theorem, nonlinear coarea theorem,
tail bound, priority claim, or submission readiness.  G1-2 and G2-1 remain
`in_progress`.
