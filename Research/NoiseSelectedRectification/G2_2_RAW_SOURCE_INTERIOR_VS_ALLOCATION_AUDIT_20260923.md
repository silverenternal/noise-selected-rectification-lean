# G2-2 raw-source interior versus disjoint allocation audit (2026-09-23)

## Checked results

Focused checks from the lake root:

```sh
lake env lean Research/NoiseSelectedRectification/G2_2RawCanonicalSourceInterior20260923.lean
lake env lean Research/NoiseSelectedRectification/G2_2DisjointificationInteriorObstruction20260923.lean
```

Both succeed.  Their `#print axioms` reports contain only Lean's standard
`propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx` or added
mathematical axiom.

`exists_rawCanonicalSource_ambientBall_at_zeroFibre` proves that every literal
zero-fibre point lies in an **open raw canonical source** and hence in a
positive-radius ambient ball contained in that source.  Together with the
previous checked
`exists_actualSlice_tangentBall_inside_ambientBall_zeroFibre`, this supplies a
local actual tangent ball in the same raw source after choosing that ambient
radius.

`one_mem_second_disjointifiedChild` and
`no_ball_subset_second_disjointifiedChild_at_one` formalize a concrete
least-index countermodel.  For the open cover

\[
U_0=(-1,1),\qquad U_1=(0,2),
\]

the point `1` is in `disjointifyCover U 1`, but no positive ball about `1` is
contained in that child.  Therefore parent openness, source membership, and
countable least-index allocation do **not** entail ambient interior of an
allocated child.

## Consequence for canonical charge

The raw source conclusion is not a lower bound for
`P2NSRSCanonicalSliceCharge.sliceCharge`: that charge is defined on the
**disjointified** `nearLevelCanonicalAllocatedStratumSlice`.  The existing
positive-charge theorems remain conditional on either a child-interior premise
(`G2_2InteriorCanonicalChildTangentBallCharge20260923`) or an explicit
actual-slice/child alignment premise
(`G2_2AlignedCanonicalChildTangentBallCharge20260923`).

A valid next bridge must prove one of the following additional facts:

1. a locally finite/open refinement with a controlled overlap-to-charge
   accounting formula; or
2. a measurable partition whose selected child contains a relative
   neighbourhood on a full-measure subpiece, plus an area/charge reassembly
   theorem for the discarded boundaries.

Neither follows from the present NSR-S allocation API, and the countermodel
rules out a proof based solely on the existing least-index construction.
