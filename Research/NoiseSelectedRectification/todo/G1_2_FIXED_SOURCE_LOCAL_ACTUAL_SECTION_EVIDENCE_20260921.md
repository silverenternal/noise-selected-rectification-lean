# G1-2 fixed-source local actual-zero-slice section evidence (2026-09-21)

## Registered local atom

`G1_2FixedSourceLocalActualSection20260921.lean` proves
`exists_owned_local_actualZeroSlice_section_graph_area`.

For one owned source and a Borel ambient set `B`, provided separately with the
local source-side certificate

```text
B ⊆ actualZeroSlice data hclean x '' closedBall p0.snd (min (r / 2) s),
```

the theorem constructs a measurable tangent `cell`.  It proves:

- `cell` is inside that local tangent ball;
- every coordinate `(p0.fst,t)` for `t ∈ cell` lies in the same compact common
  chart window `C`;
- every `y ∈ B` has `actualZeroSlice ... t = y` for some `t ∈ cell`;
- every `t ∈ cell` maps back into `B`;
- the actual-slice image has the checked normal-Gram Hausdorff formula.

The source theorem internally obtains the common chart window from the
explicit Euclidean/topological inverse agreement.  The new theorem records
its resulting two-sided graph relation in the form consumed by local section
work.

## Exact boundary

The displayed source-side image certificate is a hypothesis.  Existing
allocation APIs do **not** prove

```text
nearLevelAllocatedRectanglePiece ... i ∩ data.zeroFibre
  ⊆ actualZeroSlice data hclean x '' closedBall p0.snd q.
```

Nor do normal-window compatibility, cell ownership, or fibre purity follow
from that local construction.  Thus this atom constructs a genuine local
measurable actual-zero-slice section after local image membership is known; it
does not realize a general allocated zero-fibre restriction and does not close
G1-2 or G2-1.

## Reproduction

```sh
lake env lean Research/NoiseSelectedRectification/G1_2FixedSourceLocalActualSection20260921.lean
```

The focused replay succeeds.  Its printed transitive axiom closure contains
only `propext`, `Classical.choice`, and `Quot.sound`; it contains no `sorryAx`
or custom axiom.
