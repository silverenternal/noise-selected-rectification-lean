# N3 promoted-region gap bridge evidence

## Verified Lean artifact

`P2N3PromotedRegionGapBridge20260926.lean` compiles with

```text
lake env lean Research/NoiseSelectedRectification/P2N3PromotedRegionGapBridge20260926.lean
```

and its two declarations use only `propext`, `Classical.choice`, and
`Quot.sound` at the trusted boundary.

## Result

The promoted allocation covers the complete residual near-level set:

```text
residualNearLevelSet data (Classical.choose hnonescape)
  ⊆ nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne
```

Consequently the actual global complement has the certified gap inclusion

```text
univ \ nearLevelCanonicalAllocatedRegion ...
  ⊆ (residualNearLevelSet data (Classical.choose hnonescape))ᶜ.
```

The companion theorem `promotedRegion_self_image_and_gap` supplies the exact
`hImage`/`hGap` pair when the selected set `A` is the *whole promoted region*.
This is the strongest unconditional bridge available from the current
allocation data.

## Cell-level obstruction

For an individual allocated cell `Cₙ`, the complement `univ \ Cₙ` still
contains all other allocated cells.  The current hypotheses only certify
`univ \ ⋃ₙ Cₙ ⊆ promotedComplement`; they do not certify
`univ \ Cₙ ⊆ promotedComplement`.  Thus the generic fixed-cell ratio caller
cannot be instantiated cell-by-cell without a new cross-cell exclusion or a
cell-specific promoted complement.  No theorem upgrades the global bridge to
that stronger statement.
