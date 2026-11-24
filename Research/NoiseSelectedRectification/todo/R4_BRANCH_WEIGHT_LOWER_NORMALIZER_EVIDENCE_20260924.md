# R4 branch-weight lower-normalizer middleware — evidence

Status: **passed, registered, and included in the full trusted replay**.

Planned source:
`R4BranchWeightLowerNormalizer20260924.lean`.

On 2026-09-24 the following focused command passed:

```sh
lake env lean Research/NoiseSelectedRectification/R4BranchWeightLowerNormalizer20260924.lean
```

It printed the closures of all ten declarations, each containing only
`propext`, `Classical.choice`, and `Quot.sound`.  The source scan
`rg -n 'sorry' Research/NoiseSelectedRectification/R4BranchWeightLowerNormalizer20260924.lean`
returned no matches.

Lake registration and the display-(14) density-half-`L¹` consumer now pass.
The consolidated trusted replay checked 15,048 `VPSP` declarations.
