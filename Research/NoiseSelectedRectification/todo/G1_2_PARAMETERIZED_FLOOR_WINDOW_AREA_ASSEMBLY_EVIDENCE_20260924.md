# G1-2 parameterized floor-window area assembly — evidence (2026-09-24)

## Question and answer

The former gap was a quantifier mismatch: the refined global area constructor
selected an existential `commonWindow`, while the affine local floor theorem
returns a separately selected ambient-open floor domain at every zero-fibre
point.  `P2NSRSParameterizedCommonWindowAreaAssembly20260923.lean` closes
that constructor gap.

For a caller-supplied family

```lean
commonWindow : data.zeroFibre → Set (NSRSAmbient d)
hopen : ∀ z, IsOpen (commonWindow z)
hmem : ∀ z, (z : NSRSAmbient d) ∈ commonWindow z
```

and a common tangent dimension, the new theorem returns countable centres,
Borel pairwise-disjoint ambient cells `B`, measurable tangent cells `cell`,
exact reassembly, and the additional retained containment:

```lean
actualZeroSlice data hclean (centers i) '' cell i = B i ∩ data.zeroFibre
actualZeroSlice data hclean (centers i) '' cell i ⊆ commonWindow (centers i)
```

It also retains the existing exact Hausdorff/normal-Gram `tsum` identity.
The common-normal-rank wrapper derives the common tangent dimension and has
the same output.

## Construction and assumptions

At each literal zero-fibre centre, the pre-existing local section theorem
returns a positive radius `ε z` for which every Borel subset of
`ball z (ε z) ∩ zeroFibre` has a measurable exact actual-slice realization.
The proof uses the *smaller* family

```lean
selectedWindow z = commonWindow z ∩ Metric.ball z (ε z)
```

in the existing refined-source Lindelöf/disjointification constructor.  A
returned cell is contained in its refined parent; its exact image is therefore
inside `selectedWindow (centers i)`, hence inside the caller's `commonWindow`.
This is why the proof preserves both cover/reassembly and floor containment;
it does not restrict an already completed allocation and lose its complement.

The theorem still requires, literally:

1. clean compatibility and local stratum ownership;
2. nonempty literal zero fibre;
3. caller-open, centre-containing windows; and
4. common tangent dimension, or a common actual normal rank for the wrapper.

No claim is made that arbitrary NSR-S data yields these extra hypotheses.

## Concrete affine consequence

`G1_2AffineSheetParameterizedFloorAllocation20260923.lean` now applies the
constructor to the open domains returned by
`exists_affineSheet_open_floorDomain_at_zeroFibre`.  For each `q`, it proves
existence of a `FloorRefinedAnchoredSliceAllocation` on the affine sheet, an
existential common Hausdorff dimension, and a positive `c i` with

```lean
∀ z ∈ A.floorDomain i, c i ≤ ENNReal.ofReal
  (closedGridDerivedIntrinsicGqIntegrand q affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 z)
```

for every child.  Its exact actual-slice image is contained in that domain by
the allocation structure, and its normal-Gram area reassembly is retained.

## Boundaries that remain

This closes the **floor-window refinement constructor**, including the
concrete affine zero-fibre/floor allocation.  It does not produce an
`AnchoredCanonicalSliceBridge`, canonical nonescape, a canonical allocation
index, a match between the existential Hausdorff dimension and a canonical
label dimension, normal-tube coverage, a charge theorem, or a posterior/tail
result.  In particular it must not be cited as an affine canonical charge
conclusion.

## Focused verification

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSParameterizedCommonWindowAreaAssembly20260923.lean
lake env lean Research/NoiseSelectedRectification/G1_2AffineSheetParameterizedFloorAllocation20260923.lean
```

Both passed on 2026-09-24.  Each exported `#print axioms` report contained
only `propext`, `Classical.choice`, and `Quot.sound`; neither has `sorryAx`.
