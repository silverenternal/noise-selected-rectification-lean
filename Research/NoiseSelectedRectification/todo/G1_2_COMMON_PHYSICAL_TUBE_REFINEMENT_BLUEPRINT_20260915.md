# G1-2 common physical tube refinement blueprint

Date: 2026-09-15

Status: **testing the strongest source-valid finite compact-core refinement
which the current interfaces could conceivably imply.**  This is a blueprint,
not a new G1-2 hypothesis or a parent-gate claim.

## Candidate derived atom

The finite componentwise inverse-window result gives one positive radius in
each selected chart.  The chart-transition atom gives equality of physical
points on an already supplied overlap.  Neither result supplies an enlarged
normal domain on which a chart remains valid.  The strongest immediately
testable construction is therefore source-valid:

```text
finite compact zero-fibre core + finite product-chart sources
  -> disjoint Borel base pieces B_i, each used once,
     such that the source-valid saturated images N_i x B_i
     reassemble the selected finite near-level head.
```

Here `N_i` is the normal window actually supplied by source `i`; a piece is
not allowed to use a larger window merely because another chart has one.  In
the physical formulation, its inverse-chart image must remain in the
corresponding certified chart domain.  This is the least extra structure
needed to invoke the existing one-chart saturated trace and local COV atoms.

The proposed conclusion is deliberately stronger than mere finite cover:
the `B_i` are pairwise disjoint.  This encodes the requested one-time base
charge.  Replacing it by a bounded-multiplicity charge estimate is a distinct
candidate and is not tested by this atom.

## Finite compact-core test

Work in one global product coordinate `(t,n) in R x R`, with zero fibre
`Z = R x {0}`, compact core `K = {(0,0)}`, and near-level band
`H = R x (-3,3)`.  Let the two certified product sources be

```text
U_0 = (-1,1) x (-2,2),
U_1 = (-1,1) x (-3,1).
```

Both sources contain `K`, have the same global inverse coordinate, and have
open normal windows

```text
N_0 = (-2,2),    N_1 = (-3,1).
```

The windows are not nested.  Suppose pairwise-disjoint tangent base pieces
`B_0`, `B_1` gave an exact source-valid reassembly of the near-level source
union:

```text
((U_0 union U_1) intersect H)
  subset (B_0 x N_0) union (B_1 x N_1).
```

The point `(0,3/2)` belongs to the left side and cannot lie in the second
right-hand rectangle, forcing `0 in B_0`.  The point `(0,-5/2)` also belongs
to the left side and cannot lie in the first rectangle, forcing `0 in B_1`.
This contradicts `Disjoint B_0 B_1`.

## Exact source assumptions and conclusion

The countermodel uses only:

1. one common Euclidean product coordinate, so it does not exploit dependent
   coordinate types or missing transition maps;
2. two finite open product chart domains, each valid on its displayed normal
   window;
3. a compact literal zero-fibre core contained in both sources;
4. a bounded open near-level band containing both witness points; and
5. source-valid normal saturation over pairwise-disjoint, one-use base
   pieces.

It proves only that these premises do **not** force an exact one-use,
source-valid saturated reassembly.  It does not prove that a refinement with
bounded base multiplicity, a derived enlarged tube, an a.e.-controlled
remainder, or an independent ambient-tail estimate is impossible.

## Lean atom and retirement condition

The candidate Lean file will prove the two witness memberships, compact-core
membership, and the quantified impossibility theorem above.  It is suitable
for the trusted boundary because it is a finite set-theoretic statement.

Retire the present exact one-use/source-valid common-tube route unless a new
NSR-S-derived theorem adds one of the structures excluded by the model:

```text
(a) a justified enlarged common physical normal tube;
(b) a bounded-multiplicity charge rule with an audited summability constant;
(c) a likelihood-a.e. discarded remainder estimate; or
(d) a direct ambient tail bound for the portions requiring different windows.
```

None may be introduced merely as an assumption on the final NSR-S theorem.
Any successor must derive it from the existing geometry and then undergo an
independent composition audit before G1-2 can change state.
