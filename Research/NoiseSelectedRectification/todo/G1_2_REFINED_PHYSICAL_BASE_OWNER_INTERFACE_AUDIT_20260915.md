# G1-2 refined physical-base owner interface audit

Date: 2026-09-15

Status: **current interfaces do not derive a refined physical-base owner;
this is the remaining live geometric obligation, not a parent-gate pass.**

## Exact candidate

For each promoted Borel cell
`nearLevelCanonicalAllocatedCell(..., n)`, the desired construction would
produce a measurable family indexed by physical-base occurrences, with:

```text
cell(n) = a.e.-disjoint union of descendants D(n,j);
D(n,j) lies in one certified COV source;
the coordinate image of D(n,j) is section-controlled by one tangent base B(n,j);
B(n,j) maps to one allocated literal zero-slice charge;
the resulting charge multiplicity is uniformly finite or summably weighted.
```

This is stronger than assigning the existing stratum label to `n`: the same
literal stratum point can occur in multiple source windows, and the charge
must remember its physical-base occurrence.

## What the current interfaces actually provide

`P2NSRSNearLevelPhysicalAllocation.lean` gives Borel, pairwise-disjoint
physical cells and a source containment for each cell.  The source is chosen
before least-index disjointification, but the resulting cell is merely an
arbitrary Borel subset of that source.

`P2NSRSCanonicalNormalTangentSections.lean` then gives, **after one source
and its canonical COV certificate have already been supplied**:

1. a Borel coordinate pullback of that cell;
2. Borel tangent sections at each fixed normal coordinate; and
3. a base-normal section equivalence with a literal-fibre witness.

The three declarations do not construct a source/base-occurrence selector
for an allocated cell, partition it into section-controlled descendants, or
identify its base-normal section with one member of the disjoint allocated
zero-slice family.  In particular, Borelness of every section does not imply
containment in a product `N x B`, nor does it give a charge-preserving map
from the source-local witness to the global allocated slice.

`P2NSRSCanonicalSliceCharge.lean` proves the summability of the already
allocated literal slices.  It consumes those slices; it does not supply the
new physical-to-base map required to charge off-fibre descendants to them.

## Falsification boundary

The finite least-index empty-slice and common-tube countermodels remain
mandatory tests.  Any alleged derivation using only source containment,
Borelness, coordinate-section measurability, pairwise physical disjointness,
and canonical slice-charge summability would accept their cells.  It would
therefore incorrectly yield an own/base charge for a positive-volume cell
with empty own trace or force a prohibited one-use source-valid saturation.

Thus a successor must introduce a *derived*, not postulated, geometric map
which excludes those models: for example, compatibility of normal windows on
physical overlaps together with a measurable physical-base incidence
construction and an explicit overlap budget.  No current declaration has
that conclusion.

## Focused replay

```sh
lake env lean Research/NoiseSelectedRectification/P2NSRSNearLevelPhysicalAllocation.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSCanonicalNormalTangentSections.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSCanonicalSliceCharge.lean
lake env lean Research/NoiseSelectedRectification/P2FiniteLeastIndexAllocationObstruction.lean
lake env lean Research/NoiseSelectedRectification/G1_2_COMMON_PHYSICAL_TUBE_REFINEMENT_COUNTERMODEL_20260915.lean
```

These replays validate the stated available interfaces and countermodels; they
do not establish a refined owner, section control, or G1-2/G2-2 conclusion.
