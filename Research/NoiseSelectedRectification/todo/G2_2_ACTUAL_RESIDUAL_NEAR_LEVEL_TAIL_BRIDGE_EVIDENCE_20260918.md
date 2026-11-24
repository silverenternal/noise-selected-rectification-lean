# G2-2 actual residual near-level tail bridge (2026-09-18)

## Verified artifact

`G2_2ActualResidualNearLevelTailBridge20260918.lean` compiles with no
`sorryAx`.  It defines the literal physical tail

```text
residualNearLevelSet(data, choose(hnonescape))
  ∩ (canonicalAllocatedFiniteHead ... N)ᶜ
```

and proves that it is contained in the canonical allocated residual tail and
therefore in the shifted union of allocated cells.  This is the exact
set-theoretic bridge needed by the subset-tail transport theorem.

The reverse inclusion is not claimed: allocated open sources may extend beyond
the residual near-level set.  A separate conditional theorem records equality
if `nearLevelCanonicalAllocatedRegion ⊆ residualNearLevelSet` is supplied.

## Validation

```text
lake env lean Research/NoiseSelectedRectification/G2_2ActualResidualNearLevelTailBridge20260918.lean
```

The resulting declarations depend only on `propext`, `Classical.choice`, and
`Quot.sound`.

## Gate disposition

This closes the actual-tail-to-canonical-tail combinatorial interface for the
literal residual near-level tail.  It does not establish local Gaussian
envelopes, image realization, or the stronger reverse set inclusion; G2-2
remains `in_progress`.
