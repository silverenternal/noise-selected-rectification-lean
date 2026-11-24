# N1 affine countable piecewise-map COV assembly blueprint (2026-09-24)

## Target

Bridge cell-dependent selected maps to the one-common-map input of
`countable_normalized_probability_COV_package`.

For a countable index type, assume:

- pairwise-disjoint measurable source cells `cell i`;
- maps `localMap i : X → Y`, all measurable into the same measurable type
  `Y`;
- a measurable fallback `X → Y` off the source union;
- source measures supported on their cells; and
- exact termwise identities `map (localMap i) (mu i) = nu i`.

## Construction

`countablePiecewiseMap` chooses a local map whenever the point belongs to a
cell and uses the fallback otherwise. Pairwise disjointness makes the chosen
index unique on every cell, yielding

```text
countablePiecewiseMap cell localMap fallback x = localMap i x
```

for `x ∈ cell i`.

Measurability follows directly from the preimage identity

```text
glued ⁻¹' s =
  ((⋃ i, cell i)ᶜ ∩ fallback ⁻¹' s) ∪
  ⋃ i, (cell i ∩ localMap i ⁻¹' s).
```

Source support then gives almost-everywhere equality of the glued and local
maps for `mu i`. `Measure.map_congr` transports every local COV identity to
the common glued map, so the existing countable measure-COV package applies.

## Typed boundary

The common codomain is necessary. If the selected maps have types
`X → Y i`, neither a single glued map nor `Measure.sum nu` in one target
measure space is type-correct. A caller must first supply measurable
embeddings `Y i → Y` into a chosen common measurable target and state the
termwise COV after those embeddings.

The middleware also deliberately requires each `localMap i` on all of `X`.
If a caller only has a function on the subtype `cell i`, it must first supply
a measurable extension (or use a codomain with a measurable default and
extend by a measurable piecewise definition).
