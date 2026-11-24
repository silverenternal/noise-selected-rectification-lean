# G2-2 affine first-cell physical-base retention blueprint (2026-09-24)

## Concrete source

The anchored ambient allocation used by the affine constructor is not an
opaque partition.  Before packaging it has the literal form

```text
ambientCell i = disjointifyCover U i
```

for an open refined-source/window cover `U` with
`center i ∈ U i`.

## Atomic producer

Use label zero.  Since `Finset.range 0` is empty,

```text
disjointifyCover U 0 = U 0.
```

Consequently `ambientCell 0` is open and contains `center 0`.  Retain these
two facts while packaging the concrete allocation.  Given the retained
positive-ball inverse window and the area radius, intersect their coordinate
preimages with `ambientCell 0`, take one smaller ambient ball, and invoke the
existing selected/canonical square constructor.  The resulting same square
satisfies all of:

* selected chart image lies in the inverse-agreement window;
* selected chart image lies in the certified area ball;
* the physical square lies in `ambientCell 0`;
* its canonical base footprint is Borel;
* its canonical base footprint lies in `tangentCell 0`.

Thus its physical base lies in the same labelled anchored physical base.

## Canonical-child boundary

If an explicit `AnchoredCanonicalSliceBridge` is also retained, its literal
index gives same-child incidence and the existing retained-area middleware
constructs `AffineSameCrossImageAreaCertificate` for that exact `(0,k)`.
Union coverage alone does not construct this bridge.

## Failure gate

Do not generalize the centred-neighbourhood conclusion to every `i`.
Disjointification subtracts all earlier parents.  A later cell can be empty or
can contain its centre only as a boundary point.  The formal counterexample
uses the repeated open cover `U i = univ`, for which child one is empty.

