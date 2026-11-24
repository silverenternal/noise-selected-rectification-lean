# G1-2 finite-source-head bounded-multiplicity audit

Date: 2026-09-15

Status: **retired as a derived successor from the current NSR-S interfaces.**
The finite counting lemma is valid and already kernel-checked, but the
finite-source-head construction does not derive the geometric owner map or
the uniform tail constant which that lemma needs.  This audit changes no
parent-gate status.

## Candidate route

After the source-valid single-use common-tube route failed, the remaining
finite-head variant was deliberately weaker:

```text
one finite ambient source head
  -> section-controlled physical descendants c
  -> an allocated literal slice owner o(c)
  -> childMass(c) <= K * sliceCharge(o(c))
  -> at most M children per owner, with M independent of the final tail head.
```

If those displayed conclusions were derived, the existing theorem
`VPSP.summable_childBudget_of_owner_multiplicity` would prove a summable
physical child budget bounded by `M` times the intrinsic owner budget.  It is
therefore a legitimate *sufficient* analytic design, rather than an attempt
to restore the false own-slice inequality.

## What is actually derived

For a chosen finite `head`,
`P2NSRSFiniteSourceHeadRefinement.nearLevelAllocatedSourceHead` is measurable
and has an exact disjoint head/tail reassembly inside the promoted near-level
allocation.  The head is a finite union of **open ambient sources**.  Its
source members are indexed by pairs `(alpha,x)` with `x` a literal stratum
point.  Neither the finite-union definition nor its reassembly theorem
produces a normal-coordinate representation of an ambient cell, a tangent
base, or a map from that base to a disjoint allocated literal slice.

The verified local pieces remain separate:

* `P2FinitePhysicalRectangleAggregation.eventually_integralOn_biUnion_finset_le_sum`
  controls a finite union after allowing repeated local charges;
* `P2NSRSCanonicalSliceTailTransfer.uniformTail_of_local_canonicalSliceCharge_bound`
  gives a uniform tail only from a same-cell local charge bound; and
* `VPSP.summable_childBudget_of_owner_multiplicity` transfers a summable
  owner budget only after receiving a global finite fibre constant and a
  child-to-owner inequality.

None supplies the missing geometric arrows.  In particular, declaring every
source occurrence to be a child is not valid: the finite common-tube
countermodel has one tangent point whose positive and negative normal tails
must be represented in two different source-valid windows.  It requires
duplicating that base before one can even formulate the two local mass bounds.
The current API supplies no selected physical descendants whose sections are
controlled by those duplicated bases.

## Quantitative obstruction

The required `M` must be independent of the later countable tail split.
A per-head bound such as `M = head.card` is a finite estimate only; it cannot
be inserted into the tail theorem because the selected heads grow with the
tail cutoff.  The existing theorem
`VPSP.no_uniform_owner_multiplicity_unit` proves in Lean that an arbitrary
natural-indexed family mapped to one owner has no uniform finite fibre bound:
`Finset.range (m + 1)` defeats each proposed `m`.

This is directly relevant to the live allocation.  Its canonical label has
type `Nat -> iota`, while the Lindelof cover is obtained by a surjective
enumeration before least-index disjointification.  Current declarations give
no injectivity, active-child finite-fibre bound, summable overlap weight, or
refined base owner.  A generic multiplicity conclusion would therefore fail
already for a one-stratum label.  The finite source-head operation does not
repair that missing countable statement.

## Falsification and retirement condition

The proposed route is invalid if it uses any of the following as an unproved
assumption while claiming to derive the G1-2 bridge:

```text
(i)  a normal-section-controlled descendant for each source occurrence;
(ii) a map from every descendant to a literal allocated slice base;
(iii) a uniform multiplicity or summable overlap coefficient; or
(iv) an a.e. estimate for the ambient part omitted by the descendants.
```

Items (i), (ii), and (iv) are exactly the missing physical redistribution;
(iii) is additional countable geometric information.  The existing
least-index empty-slice obstruction and the source-valid common-tube
countermodel reject attempts to obtain them merely from Borelness, finite
source membership, finite union reassembly, or local chart COV.

The multiplicity successor may be reopened only after a new NSR-S-derived
construction gives a refined owner (a physical base occurrence, not merely a
stratum label), section-controlled descendants, and either a uniform finite
fibre proof or explicitly summable overlap weights.  It must also bound the
unrepresented ambient remainder.  Until then the direct same-cell charge
bridge identified in `G1_2_NEXT_EARLIEST_ATOM_AUDIT_20260915.md` remains the
earliest live target.

## Fresh verification

The following focused replays exited zero from the repository root on
2026-09-15:

```sh
lake env lean Research/NoiseSelectedRectification/P2NSRSOwnerMultiplicity.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSNearLevelPhysicalAllocation.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSCanonicalSliceTailTransfer.lean
lake env lean Research/NoiseSelectedRectification/P2FinitePhysicalRectangleAggregation.lean
```

The printed declarations use only `propext`, `Classical.choice`, and
`Quot.sound`.  These checks validate the cited conditional counting,
allocation, tail, and finite-union facts; they prove no derived multiplicity,
G1-2, G2-1, or G2-2 conclusion.
