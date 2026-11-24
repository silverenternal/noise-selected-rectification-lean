# G1-2 allocated saturated refinement atom (2026-09-18)

`G1_2AllocatedSaturatedRefinementAtom20260918.lean` kernel-checks three
conditional facts for a chart `chart : S × V → X` and pairwise-disjoint base
cells: the zero-normal slice image is nonempty exactly when its base cell is
nonempty; it lies in the corresponding saturated tube image; and chart
injectivity plus disjoint base cells imply pairwise-disjoint zero-normal slice
images.

The module has no `sorryAx`; independent replay reports only ordinary Lean
logical axioms (`propext`, `Classical.choice`, `Quot.sound`). It is registered
in the lake manifest and trusted-boundary import.

These are explicit saturated-refinement hypotheses. The current general
NSR-S allocation does not construct such saturated descendants or prove the
required chart injectivity/base partition, so this atom does not close G1-2.
The parent gate remains `in_progress`.
