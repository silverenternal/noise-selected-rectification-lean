# G1-2 chart-transition normal-window compatibility (2026-09-18)

## Verified atom

`G1_2ChartTransitionNormalWindowCompatibility20260918.lean` is a kernel-checked
set-theoretic bridge.  For two `OpenPartialHomeomorph`s `cx`, `cy`, if a named
window `Wx` maps into `Wy` on the transition source, then

```text
cx.symm '' (Wx ∩ (cx.symm.trans cy).source) ⊆ cy.symm '' Wy.
```

With the reverse map and source containment in both directions, the two
physical inverse images are equal.  The file imports the existing Euclidean
chart transition and uses no `sorry` or project axioms (its declarations only
depend on `propext`, classical choice, and quotient soundness).

## Scope and gap

The existing transition theorem supplies ambient-overlap compatibility only;
it does not prove that a zero-normal window in one chart maps to a zero-normal
window in another.  Therefore the `hmap`/`hback` certificates remain explicit
G1-2 obligations.  This atom must not be promoted to a general NSR-S
normal-window compatibility theorem.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/G1_2ChartTransitionNormalWindowCompatibility20260918.lean
```

passed on 2026-09-18.
