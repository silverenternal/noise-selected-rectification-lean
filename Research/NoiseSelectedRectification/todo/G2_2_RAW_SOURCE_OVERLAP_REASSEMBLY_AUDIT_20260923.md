# G2-2 raw-source overlap reassembly audit (2026-09-23)

## Checked atom

Focused replay from the lake root:

```sh
lake env lean Research/NoiseSelectedRectification/G2_2RawSourceOverlapReassembly20260923.lean
```

The replay succeeds.  Both declarations print only Lean's standard
`propext`, `Classical.choice`, and `Quot.sound`; they use neither `sorryAx`
nor an added axiom.

The checked statements are:

\[
 \mu(B)\leq \sum_{n\geq0}\mu(B\cap U_n)
 \quad\text{when}\quad B\subseteq\bigcup_n U_n,
\]

and its finite-head analogue.  They are generic outer-measure inequalities,
so they apply to the NSR-S intrinsic measure and the raw canonical sources.
They are the only direction supplied by cover membership alone: a local raw
source ball can be charged to the **overlap-counted** source series.

## Why this does not repair the canonical slice-charge route

The canonical budget is the sum of disjointified allocated-slice charges:

\[
 \sum_n \mu(A_n\cap Z),
\]

whereas raw overlap accounting produces

\[
 \sum_n \mu(U_n\cap Z).
\]

There is no upper comparison of the second series by the first (or by the
single intrinsic mass) in the current API.  The exact elementary obstruction
is the one-point probability space with `B = X` and `U_n = X` for every
`n`.  Then

\[
 \mu(B)=1,\qquad \sum_n\mu(B\cap U_n)=\sum_n1=\infty.
\]

After least-index disjointification, the first allocated child is `X` and
all later children are empty, so the literal allocated charge is exactly `1`.
The current enumeration/source construction permits repeated and arbitrarily
overlapping open sources; it contains no bounded-multiplicity or locally
finite condition that excludes this model.

Thus raw-source reassembly can be used for a **finite local physical
estimate** only if the theorem is formulated with its explicit
overlap-counted right side, or if a separate finite overlap constant is
proved and carried.  It cannot replace the global summable
`sliceCharge` budget, and it cannot turn raw source interior into positive
charge of one allocated child.

## Exact next bridge

A route that could discharge the gap must supply one of the following extra
certificates, none of which follows from the present NSR-S allocation API:

1. a measurable partition of unity or ownership weights `w_n` with
   `∑' n, w_n = 1` almost everywhere on the relevant slice, plus a weighted
   COV/area transport; or
2. a locally finite raw-source refinement and a uniform multiplicity bound,
   followed by a theorem whose physical and intrinsic estimates both retain
   that multiplicity constant; or
3. a direct same-cell allocation theorem, which is the existing target.

The atom is deliberately unregistered pending a decision to make
raw-overlap accounting part of the proof architecture.  It does not change
G2-2's parent status.
