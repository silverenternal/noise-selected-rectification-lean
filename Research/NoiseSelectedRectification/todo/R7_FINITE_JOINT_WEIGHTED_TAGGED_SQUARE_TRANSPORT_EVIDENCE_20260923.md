# R7 finite jointly weighted tagged-square transport — evidence (2026-09-23)

## Scope

This atom fills R7-COV-3 at the finite product-measure level.  It transports a
jointly measurable weight `w (t, u)` through the branch-aware map
`(x, u) ↦ ((x², sign x), u)` on closed square windows `Icc a b` with
`0 < a ≤ b`.  The auxiliary coordinate is retained and the weight is not
restricted to the earlier one-dimensional form `w (x²)`.

## Formal artifact

`R7FiniteJointWeightedTaggedSquareTransport20260923.lean` defines:

```lean
squareSignJointMap (x, u) = (squareSignMap x, u)
tagPosJointMap (t, u) = (tagPos t, u)
tagNegJointMap (t, u) = (tagNeg t, u)
```

and finite product measures

```lean
jointWeightedSource J ν w    = ((source J).prod ν).withDensity (fun (x,u) => w (x²,u))
jointWeightedSourceNeg J ν w = ((sourceNeg J).prod ν).withDensity (fun (x,u) => w (x²,u))
jointWeightedTarget J ν w    = ((target J).prod ν).withDensity w.
```

For every s-finite auxiliary measure `ν` and measurable joint weight `w`, it
proves the positive and negative branch identities:

```lean
Measure.map squareSignJointMap (jointWeightedSource (Icc a b) ν w) =
  Measure.map tagPosJointMap (jointWeightedTarget (Icc a b) ν w)

Measure.map squareSignJointMap (jointWeightedSourceNeg (Icc a b) ν w) =
  Measure.map tagNegJointMap (jointWeightedTarget (Icc a b) ν w).
```

The proof first lifts the already certified finite scalar pushforward using
`Measure.map_prod_map`, then applies the general `map_withDensity_comp`
identity.  Finiteness of the scalar `Icc` branches is instantiated explicitly;
the untouched auxiliary measure only needs `SFinite`.

## Validation

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/R7FiniteJointWeightedTaggedSquareTransport20260923.lean
```

Passed.  The exported theorems report only `propext`, `Classical.choice`, and
`Quot.sound`; no `sorryAx` occurs.

## Boundary

This establishes only an abstract finite-window product transport.  It does
not yet identify the R7 source/target binds with these product measures,
reassemble the two branches, address the zero fibre, normalize a posterior,
or establish an exhaustion/tail/TV statement.  Those remain R7-COV-4 and
R7-COV-5 work.

The module is registered and passed the full replay jointly with the affine
rectangle certificate: 9,681 build jobs, 13,442 trusted declarations, and
coverage 531 cited / 1,031 local / 0 missing / 0 uncovered. Snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260923_joint_lift_rectangle.json` SHA-256:
`d67f08523929a0c7e54d18934b7798a4f41d4ef31031d871567944b9ad34336a`.
