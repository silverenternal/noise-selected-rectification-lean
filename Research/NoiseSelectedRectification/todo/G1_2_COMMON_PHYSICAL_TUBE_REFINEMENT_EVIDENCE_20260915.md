# G1-2 common physical tube refinement evidence

Date: 2026-09-15

Status: **passed as a finite countermodel to the exact one-use,
source-valid common-tube route; it does not close G1-2.**

## What Lean proves

`G1_2_COMMON_PHYSICAL_TUBE_REFINEMENT_COUNTERMODEL_20260915.lean` works in
one literal global product coordinate `(t,n) in R x R`.  It defines

```text
T  = (-1,1),
N0 = (-2,2),  N1 = (-3,1),
U0 = T x N0,  U1 = T x N1,
H  = R x (-3,3),
K  = {(0,0)}.
```

The checked declarations establish that `(0,3/2)` and `(0,-5/2)` belong to
`(U0 union U1) intersect H`, and that the compact literal zero-fibre core
`K` lies in `U0 intersect U1`.  Most importantly, for arbitrary tangent base
sets `B0`, `B1`, Lean proves

```text
Disjoint B0 B1 ->
not ( ((U0 union U1) intersect H)
      subset ((B0 x N0) union (B1 x N1)) ).
```

The first witness forces `0 in B0`, because `3/2` is outside `N1`.  The
second forces `0 in B1`, because `-5/2` is outside `N0`.  Their conjunction
contradicts disjointness.  This is a direct finite obstruction to exact
reassembly by source-valid normal saturation over a single-use base split.

## Exact scope

The model already grants structure missing from the live NSR-S interface:
one common Euclidean coordinate, finite open product sources, explicit
normal windows, and a compact core common to both sources.  Consequently its
failure is not caused by dependent coordinate types, a missing chart
transition, a countable-selection issue, or lack of compactness.

It is nevertheless a set-theoretic countermodel, not an instantiation of an
arbitrary NSR-S skeleton.  It refutes only an implication based on the listed
premises plus:

```text
each physical saturated descendant must remain in the normal window of the
one source to which its pairwise-disjoint base piece is assigned.
```

It does not refute a derivation with a justified enlarged common tube,
bounded charge multiplicity, an a.e.-controlled omitted region, or a distinct
ambient tail estimate.  In particular it proves no coarea inequality, no
literal `G_q` comparison, no posterior theorem, and no G1-2/G2-2 conclusion.

## Reproduction

From `/home/hugo/codes/noise-selected-rectification-lean` on 2026-09-15:

```sh
lake env lean Research/NoiseSelectedRectification/G1_2_COMMON_PHYSICAL_TUBE_REFINEMENT_COUNTERMODEL_20260915.lean
lake build Research.NoiseSelectedRectification.G1_2_COMMON_PHYSICAL_TUBE_REFINEMENT_COUNTERMODEL_20260915
lake env lean scripts/NSRTrustedBoundary.lean
```

The focused replay and registered build passed; the build completed `2480`
jobs.  The five declarations print only `propext`, `Classical.choice`, and
`Quot.sound`.  The transitive trusted-boundary replay completed with:

```text
NSR transitive trusted boundary checked 11242 VPSP declarations
```

## Route decision

The exact one-use/source-valid finite common-tube refinement is **retired as
an unconditional G1-2 route**.  A successor is admissible only after it
derives, rather than assumes, at least one of the following:

```text
(a) a common physical normal extension valid across the required overlap;
(b) a finite/countable bounded-multiplicity base-charge estimate;
(c) a likelihood-a.e. bound for the non-reassembled remainder; or
(d) an independent ambient tail bound for that remainder.
```

That successor must state its multiplicity or remainder constant explicitly,
compose it with the local COV and slice-charge atoms, and receive an
independent audit before any parent gate can change.
