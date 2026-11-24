# N1 affine a.e. global live posterior: literal-object static audit

Date: 2026-09-24

Scope: second-stage N1/G2 only.  QTDS and the former JMAA submission are not
part of this audit.

## Result

A minimal a.e. global caller has been drafted in
`N1AffineAEGlobalLivePosteriorComposition20260924.lean`.  It composes:

1. `PairIndexedC1AEOwnedCover.restrict_target_eq_sum_restrict_cell`;
2. literal local live measure COV;
3. the dependent-Sigma common target and disjoint tag supports;
4. the direct Gaussian finite-`tsum` bound;
5. countable piecewise-map normalized COV.

The theorem deliberately exposes the handoff

```lean
hcomponent : ∀ p,
  μ.restrict (C.cell p) =
    affineCorrectedExplicitCellMeasure (P p) prior epsilon
```

and the cell identity

```lean
hcell : ∀ p, C.cell p = (P p).cell
```

These are the smallest premises that make all source measures and physical
cells definitionally/literally compatible.

## Dimensional audit

The concrete boundary-null producer proves almost-everywhere coverage for

```lean
(Measure.euclideanHausdorffMeasure 1 : Measure Plane)
```

on `affineSheetNSRSSkeleton.zeroFibre`.  Its candidates are intersections of
two subsets of that one-dimensional zero fibre.

The live physical source is instead

```lean
((volume : Measure Plane).restrict P.cell).withDensity
  (affineAlignedPhysicalWeight P prior epsilon)
```

on a two-dimensional normal-tube cell.  Therefore the existing `H¹`
boundary-null theorem does **not** prove `hcomponent`, and
`affineCoreCrossImageAECandidateCover` cannot instantiate the new caller.
This is a literal measure mismatch, not a missing rewrite.

## What is now closed

Once `hcell` and `hcomponent` are supplied, the caller derives termwise
subset-COV from the a.e.-owned cover payload and positivity from the existing
one-cell theorem.  It then derives:

- `μ.restrict target` equals the countable sum of corrected tube measures;
- source and dependent-Sigma target components are mutually singular;
- the Gaussian majorant makes the total live/corrected mass finite;
- both normalized sums are probability measures;
- the piecewise physical-to-selected map gives exact normalized global COV.

At the fixed `epsilon` of this caller, the Gaussian theorem is used in its
finite-`tsum` form.  The stronger uniform finite-head tail theorem already
composes with the same fixed disjoint `P` family, but it requires the
quantified payload

```lean
∀ epsilon, 0 < epsilon → epsilon < 1 → ∀ p,
  HasAffineAlignedMeasurableSubsetCOV (P p) prior epsilon
```

rather than the single-noise payload stored in `C`.  No uniform-in-noise
claim is inferred from the fixed-noise caller.

## Earliest unresolved producer

The missing geometric producer must construct a pair-indexed family of
two-dimensional physical tube cells which is a.e.-owned for the same
two-dimensional weighted source measure and proves its owned restrictions
are the literal `affineCorrectedExplicitCellMeasure`s.  An alternative is to
prove a setwise disjoint physical-tube partition first; then the older exact
global caller applies directly.

The existing one-dimensional relative-interior core cover remains useful for
intrinsic charge/reassembly, but it cannot serve as this producer without a
new thickening/disintegration theorem that explicitly connects `H¹` base
measure, normal Lebesgue measure, and the corrected density.

## Verification status

Root replayed the module with `lake env lean` on 2026-09-24 after repairing
two explicit `Pairwise` unfoldings.  The theorem now elaborates with only
`propext`, `Classical.choice`, and `Quot.sound`; it has been registered in
`lakefile.lean` and the trusted-boundary import list.  Full-project replay is
still pending together with the all-child and countable-tube batch.
