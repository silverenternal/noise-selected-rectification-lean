# N1/G2 uniform core tubes and compact-head thickening blueprint (2026-09-24)

## Lean-facing statement

For one safe core point, choose the two geometric refinements
`exists_affinePairC1_refinement` and
`exists_affinePairC1_halfRadius_compactContainment` before supplying a prior
or a noise parameter.  Package the resulting C1 tube and its compact chart
sandwich.  The same package must then satisfy exact live COV for every
Gaussian-compatible prior and every positive `epsilon`.

Apply Lindelof to these epsilon-independent open cells.  This gives one
countable family covering the safe core whose geometry is fixed once and for
all; only the measure/COV proof is instantiated at a later `prior, epsilon`.

For any compact set `K` contained in the resulting open candidate union,
prove

```lean
exists delta > 0, Metric.thickening delta K ⊆ candidateUnion
```

and hence every ambient ball of radius `delta` centred on `K` is contained in
the same candidate union.  Specialise this to compact subsets of the affine
zero fibre, including compact subsets of a bounded horizontal tangent head.

## Dependency edges

1. `N1AffinePairC1ExactLiveCOVClosure20260924`: both geometric refinements
   and the compact-sandwich exact COV theorem.
2. `N1AffineCountableCorePhysicalTubeCover20260924`: the raw point-centred
   tube and preservation of its centre/allocation.
3. Mathlib `IsCompact.exists_thickening_subset_open`.

## Atomic proof plan

1. Package a geometric point tube with a dependent compact sandwich.
2. Prove its exact COV uniformly in `prior` and positive `epsilon`.
3. Extract a countable subcover from the already fixed geometric family.
4. Prove the candidate union open.
5. Apply the compact/open thickening theorem and derive the ball-union tube.

## Falsification and retirement gate

The safe relative-interior cores cover the zero fibre only almost everywhere;
their literal union can omit boundary points.  Therefore compactness alone
does **not** imply that an arbitrary closed horizontal segment lies in the
candidate union.  A compact-head theorem must retain the explicit hypothesis
`K ⊆ candidateUnion`, or obtain such a compact `K` later by inner regularity
inside `candidateUnion ∩ zeroFibre`.  No theorem in this atom may silently
upgrade the existing a.e. core cover to setwise coverage of the whole head.

