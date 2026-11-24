# G1-2 forward actual-slice certificate forces fibre purity (2026-09-21)

## Countermodel boundary

`G1_2OwnerIncidenceFibrePurityCountermodel20260918.lean` proves that owner
incidence and an exact zero-fibre restriction do **not** imply fibre purity of
an ambient allocated cell.  `P2NSRSAllocatedPieceActualZeroSliceObstruction.lean`
separately rules out identifying a general ambient near-level rectangle piece
with a zero-slice image: off-fibre normal points are present in such pieces.
Therefore no theorem below claims that allocation automatically gives purity.

## Registered kernel theorem

`G1_2AllocatedForwardSliceForcesFibrePurity20260921.lean` registers two
local statements.  On the owned actual-zero-slice ball, assume explicitly

```text
allocatedPiece ⊆ actualZeroSlice(x) '' cell
```

for a measurable tangent cell `cell`.  Since the established local
actual-zero-slice image lies in `zeroFibre`,
`exists_owned_forward_slice_realization_forces_allocated_fibre_purity`
derives

```text
allocatedPiece ⊆ zeroFibre.
```

If the reverse normal-window certificate
`actualZeroSlice(x) '' cell ⊆ allocatedPiece` is also supplied,
`exists_owned_two_sided_slice_realization_eq_allocated_piece` derives the
exact whole-piece image equality.  Thus an independently stated
fibre-purity premise is redundant **only after** the explicit forward
actual-slice-image certificate has been supplied.

## Validation

```sh
lake env lean Research/NoiseSelectedRectification/G1_2AllocatedForwardSliceForcesFibrePurity20260921.lean
```

passed.  Both printed axiom closures contain only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` or custom axiom is present.

## Scope

The forward image certificate is the live geometric obligation.  It is not
derived from near-level allocation, owner labels, measurability, compact-core
coverage, or local stratum ownership.  This atom removes one redundant
conditional premise from the single-piece G1-2/G2-1 composition; it does not
close the general allocation-to-chart realization, countable compatibility,
or area/tail gates.  G1-2 and G2-1 remain `in_progress`.
