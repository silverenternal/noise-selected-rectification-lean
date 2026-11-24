# N1 affine literal one-time ambient reassembly blueprint — 2026-09-24

## Objective

Aggregate local affine normal-tube estimates without repeating a canonical
child charge over every anchored index.

## Literal objects

- one `ContinuousFloorRefinedAnchoredSliceAllocation A`;
- one nonescape witness `hnonescape` and one zero-fibre witness `hne`;
- the exact cross-image `affineJointImage A hnonescape hne (i,k)`;
- one measurable, pairwise-disjoint ambient family `cell : ℕ × ℕ → Set Plane`;
- one physical density and one uniform normal constant;
- the coefficient `c i` used in the existing closed-grid floor bound.

No canonical child, centre, index, density, or measure is replaced during the
aggregation.

## Atomic target

First retain the sharper local target on the current literal aligned cell:

```text
∫⁻ P.cell physicalWeight
  ≤ normalConstant * (P.R.c 0 * H¹(affineJointImage P.R.A ... (0,0))).
```

This one-cell handoff uses `P.areaCertificate` without changing `P`, its
centre, or its indices.

For global reassembly, assume the analogous local estimate at every cross
index. In exact form:

Assume the local estimate retains its own one-use source charge:

```text
∫⁻ cell(i,k) physicalWeight
  ≤ normalConstant * (c i * H¹(affineJointImage A hnonescape hne (i,k))).
```

Then countable additivity of the disjoint ambient cells and the existing
one-time intrinsic-charge theorem give

```text
∫⁻ ⋃(i,k), cell(i,k) physicalWeight
  ≤ normalConstant * intrinsicMeasure(zeroFibre).
```

## Acceptance

1. The Lean theorem compiles.
2. The local aligned theorem retains the exact `(0,0)` cross-image of
   `P.R.A` certified by `P.areaCertificate`.
3. The global right side uses `affineJointImage ... p` with the same `p` as the
   left cell.
4. No termwise replacement by `sliceCharge k` occurs.
5. A finite-mass corollary requires explicit finiteness of both factors.
6. The audit records why the current label-zero local theorem does not yet
   instantiate the family theorem.

## Scope boundary

This is a reassembly middleware theorem. It does not construct the ambient
family, prove that it covers a near-level region, or generalize the current
`(0,0)` aligned square to all cross-indices.
