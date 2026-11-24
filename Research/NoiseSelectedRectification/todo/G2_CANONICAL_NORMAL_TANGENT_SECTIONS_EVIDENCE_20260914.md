# G2 canonical normal/tangent Borel sections: evidence

## Scope

`P2NSRSCanonicalNormalTangentSections.lean` takes an arbitrary Borel subcell
of one certified canonical square-COV source and places its nonlinear image in
the derivative-derived normal/tangent product coordinate.  This is the
measurability predecessor needed before a relative Fubini or coarea argument
can be stated for an allocated canonical cell.

## Checked declarations

1. `measurableSet_canonicalOwnedCoordinateSubcell` proves that the coordinate
   representative of a Borel subcell is Borel.  It uses the existing Borel
   nonlinear image theorem and the continuous canonical ambient equivalence.
2. `measurableSet_canonicalOwnedTangentSection` proves that for every fixed
   normal coordinate, its tangent section is Borel.  The proof is the
   measurable preimage under `t |-> (a,t)`.
3. `mem_base_canonicalOwnedTangentSection_iff` identifies the section at the
   base normal coordinate by literal witnesses in the physical subcell.  A
   witness lies in the actual `forward = target` fibre and has exactly the
   displayed normal/tangent coordinate.

## Verification

```
lake env lean Research/NoiseSelectedRectification/P2NSRSCanonicalNormalTangentSections.lean
```

The module checks without `sorryAx`; its printed axioms are only `propext`,
`Classical.choice`, and `Quot.sound`.

## Exact remaining bridge

This is not relative coarea.  It supplies neither:

* a product-measure identity for the nonlinear COV image restricted to a
  normal tube;
* an equality or bound comparing its zero-normal tangent section with the
  allocated Euclidean Hausdorff slice charge; nor
* a uniform Jacobian/disintegration estimate across canonical cells.

The needed next theorem must establish the normal-tube Fubini/COV identity on
the *same* Borel subcell, followed by a relative area/coarea comparison to the
canonical allocated charge.  Borel sections alone cannot justify that step.
