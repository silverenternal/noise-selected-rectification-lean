# G2-2 exact coordinate-preimage audit — 2026-09-23

## Question

Can the literal premise

```lean
sourceCell = T ⁻¹' productCell
```

from `G2_2NonlinearProductDisintegrationInterface20260923` be instantiated
for the refined NSR-S COV coordinate cell?

## Kernel-checked result

`G2_2CoordinateCellExactPreimage20260923.lean` compiles with only standard
Lean axioms.  With

```lean
chart := euclideanRankSelectedProductChart data.forward hf x
e     := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
T w   := WithLp.ofLp (e w)
coordinateCell := e ⁻¹' (chart '' cell)
productCell := canonicalOwnedCoordinateSubcell data hclean x cell
```

it proves the exact equality

```lean
coordinateCell = T ⁻¹' productCell.
```

The proof has two separate checked components:

1. `T` is injective, because `WithLp.toLp 2 ∘ T = e` and `e` is a continuous
   linear equivalence.
2. The existing transition theorem identifies `T '' coordinateCell` exactly
   with `productCell`; injectivity gives `T ⁻¹' (T '' coordinateCell) =
   coordinateCell`.

This applies to every physical `cell`; a refined allocated COV cell is a
special case.  No source-window hypothesis is needed for this set identity.
The window hypothesis remains necessary for the separate nonlinear inverse
COV identity that transports the original physical-cell integral to
`coordinateCell`.

## What this does and does not close

This closes the **literal set-preimage** premise of the generic nonlinear
product-disintegration interface for the existing frozen Euclidean-to-raw
coordinate transition.  The prior project state had only the forward image
identity, which was insufficient by itself because a non-injective map can
have a larger preimage of its image.

It does **not** supply the other premises of that interface:

- Borelness of `coordinateCell` and `productCell` must still be obtained from
  the refined COV-cell certificate and Borel physical subcell assumptions.
  The existing canonical Borel-subcell theorem provides the latter under its
  ownership/source hypotheses.
- Most critically, the global weighted pushforward
  `Measure.map T (volume.withDensity J) = normalMeasure.prod tangentMeasure`
  is not derived.  The existing scalar counterexample and Jacobian audit show
  that it cannot be inferred from injectivity or this set equality.
- A generic allocated Borel subcell is not thereby a normal×tangent rectangle;
  this proof only identifies its curved product-coordinate representative.

## Disposition

**complete (set-level atom):** exact `hcell` is available for the Euclidean
coordinate cell and canonical product subcell.

**blocked (measure-level G2-2 bridge):** the Jacobian/Radon--Nikodym
calibration, rather than the source-preimage equality, remains the live
obligation.  No NSR-S global mass, tail, or publication claim is upgraded.
