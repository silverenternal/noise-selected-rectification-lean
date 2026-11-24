# G2-2 affine global-chart / canonical-consumer bridge evidence (2026-09-24)

## Kernel-checked atoms

`G2_2AffineGlobalChartCanonicalBridgeObstruction20260924.lean` first
constructs the literal global affine-sheet product coordinate

```text
(s,v) ↦ (v,s),       (u,t) ↦ (t,u).
```

in the project's Euclidean ambient and proves both inverse identities.  This
establishes that the displayed coordinate is a valid global coordinate model.

The same file then proves a failure gate.  On the real line, the identity is a
global affine homeomorphism and `nonNaturalLocalSource x = ball x (x^2+1)`
satisfies the local source contract (open and containing its centre).  Yet its
entire global domain is not contained in the local source at zero.  Therefore
global affine-chart validity and that local contract alone do not yield a
bridge to a separately selected local source.

## Why this addresses the current interface

The current `IsCanonicalOwnedCOVCell` is tied to
`rankSelectedOrthogonalProductChart(...).source`, rather than to an arbitrary
coordinate model.  Its source conjunct is exactly

```lean
localCOVCellSource (x : NSRSAmbient d) r ⊆
  (rankSelectedOrthogonalProductChart data.forward ... x).source.
```

The explicit global chart has not been inserted into this definition and has
not been called a canonical cell.  The countermodel rules out deriving this
conjunct merely from global invertibility and generic local-source facts.

## Exact re-entry condition

A proof using the explicit affine chart must add a theorem for the actual
selected strict-IFT source: a common `r > 0` with the source containment above
at every affine-sheet base point.  It must also bridge coordinate agreement,
injectivity, measurable/differentiable structure, and determinant estimates
required by the existing COV consumer.  Alternatively a canonical-consumer
redesign must be fully replayed and proved to give the same or an included
current canonical region.

The existing selected-source local-ball theorem remains only pointwise.  It
provides `∀ q, ∃ r_q > 0`, not the common-radius theorem.

## Focused replay

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/G2_2AffineGlobalChartCanonicalBridgeObstruction20260924.lean
```

The command passed on 2026-09-24.  Each printed declaration depends only on
Lean's standard `propext`, `Classical.choice`, and `Quot.sound`; source scan
found no `sorry`, `sorryAx`, or custom axiom.

## Claim boundary

This proves a global-coordinate atom and a logical obstruction only.  It does
not prove selected-source transport, a uniform COV grid certificate,
`HasCanonicalNearLevelNonescape`, a canonical allocation, slice charge,
Gaussian tail, NSR-S, posterior PDE, or OU statement.
