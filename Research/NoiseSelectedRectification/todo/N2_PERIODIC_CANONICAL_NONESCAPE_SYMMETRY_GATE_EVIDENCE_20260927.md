# Periodic original canonical nonescape: exact symmetry gate

`N2PeriodicCanonicalNonescapeSymmetryGate20260927.lean` proves the actual
periodic residual is invariant under horizontal two-shifts and every point
with residual norm below `1/8` can be shifted into a fixed compact core.
Using the existing compact-core canonical gap, it then proves
`HasCanonicalNearLevelNonescape periodicNSRSSkeleton ...` **provided** the
literal original least-grid `canonicalPhysicalRegion` has the following
backward transport property for every integer shift and point:

```text
periodicPlaneTwoShift k x ∈ canonicalPhysicalRegion →
  x ∈ canonicalPhysicalRegion.
```

That source-region property is an explicit theorem hypothesis and remains
unproved. Periodicity of `F` and its derivative does not by itself make
independently selected strict-IFT neighborhoods or the least-grid chosen
sources equivariant. Gaussian decay also does not establish this pointwise
nonescape predicate. The module is therefore a precise conditional bridge,
not a periodic `hnonescape` producer.

Focused `lake env lean` passed. The three printed axiom sets contain only
`propext`, `Classical.choice`, and `Quot.sound`; no `sorry` or custom axiom.
