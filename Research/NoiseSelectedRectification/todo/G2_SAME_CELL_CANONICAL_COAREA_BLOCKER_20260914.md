# G2 same-cell canonical coarea bridge: finite-head evidence and blocker

Status: `in_progress`; the finite bookkeeping component is Lean-verified, but
the nonlinear same-cell coarea/Jacobian comparison is still missing.

## Verified finite-head atom

`P2NSRSCanonicalFiniteHeadCharge.lean` proves, for every finite `head`,

```text
intrinsicMeasure (union_{n in head} allocatedZeroSlice_n)
  = sum_{n in head} sliceCharge_n.
```

It also proves that any finite family satisfying the genuine per-cell premise

```text
contribution_n <= C * sliceCharge_n
```

is bounded by `C` times the intrinsic measure of the union of those same
allocated zero slices.  This uses the literal Borel/disjoint allocation and
introduces neither a new cover nor a repeated stratum weight.

## What the existing code establishes

1. `nearLevelCanonicalAllocatedCell n` is a Borel `disjointifyCover` piece of
   one open canonical source.
2. Its labelled zero slice is exactly
   `nearLevelCanonicalAllocatedCell n ∩ stratum(label n)`, and all labelled
   zero slices are Borel and pairwise disjoint.
3. A local owned inverse tangent chart has an exact area identity on each
   measurable *source subcell* inside one sufficiently small closed tangent
   ball (`P2FixedChartAreaFormula`).
4. A compact local inverse cell has a true Gaussian physical-mass upper bound
   by a projected-normal Gaussian integral (`P2NSRSInverseCellProjectedGaussian`).

These four facts do not imply the desired per-allocated-cell premise.

## Exact remaining bridge

For each canonical allocation index `n`, one needs a measurable normal/tangent
domain based at that cell's selected canonical source, whose nonlinear image
contains the relevant portion of `nearLevelCanonicalAllocatedCell n`, and a
same-domain disintegration/Jacobian estimate of the form

```text
epsilon^(-normalRank) * physicalLikelihoodMass(A_n, epsilon)
  <= C_n * integral_{A_n ∩ zeroFibre} G_q d Hausdorff,
```

with a constant usable uniformly in the tail argument (or absorbed in the
single literal `G_q` integrand).  The RHS must be the allocated slice of this
same `n`, not the full stratum and not an independently selected local ball.

## Why the current local results cannot be promoted

The allocation is made by `disjointifyCover` after the Lindelof selection.
Thus one allocated cell, and especially its zero slice, is an arbitrary Borel
difference of earlier open sources.  It is contained in its own open source,
but the current local area/COV modules provide estimates only for an explicitly
chosen chart image or a compact tangent subball.  No theorem presently gives:

1. a measurable product-coordinate preimage for the whole disjointified cell;
2. a normal-slice Fubini/coarea disintegration for that preimage;
3. comparison of its resulting tangent factor with the literal allocated
   Hausdorff slice charge; or
4. a tail-uniform coefficient after these comparisons.

Merely covering an allocated cell by local balls would also be insufficient:
the resulting local slice charges can overlap and need not sum to the one
canonical `sliceCharge n`.

## Next atom

Prove a **relative coarea restriction theorem** for a single canonical source:
given an arbitrary Borel ambient subset `B` of its local product chart, its
normal rescaled mass is controlled by the Hausdorff integral over
`B ∩ zeroFibre`, with the actual chart Jacobian and prior factor.  Only after
that theorem can `B = nearLevelCanonicalAllocatedCell n` be substituted and
the finite-head identity above used without owner multiplicity loss.
