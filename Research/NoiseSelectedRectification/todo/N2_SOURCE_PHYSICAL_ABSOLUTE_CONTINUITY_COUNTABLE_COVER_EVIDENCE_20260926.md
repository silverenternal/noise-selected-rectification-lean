# N2 countable covered-cell absolute continuity — evidence (2026-09-26)

`N2SourcePhysicalAbsoluteContinuityCountableCover20260926.lean` closes the
local-to-global nullity adapter needed when a physical allocation is covered
by countably many cells.  The theorem
`absolutelyContinuous_of_countable_cover` assumes a countable family
`cells : ℕ → Set X`, exact coverage `⋃ i, cells i = univ`, and restricted
certificates
`ν.restrict (cells i) ≪ μ.restrict (cells i)` for every index.  It proves
`ν ≪ μ` by testing a source-null measurable set, proving each intersection
with a cell is physical-null, and applying countable-union nullity.  Cells
need not be disjoint or measurable for this nullity statement; exact coverage
is essential.

This is measure-theoretic middleware only.  It does not construct physical
absolute continuity for the NSR allocation and does not imply chart,
Hausdorff/coarea, Jacobian, epsilon-dependent domination, or posterior
transport.  The existing empty-cell obstruction remains valid for families
without coverage.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/N2SourcePhysicalAbsoluteContinuityCountableCover20260926.lean
```

passes.  The declaration uses only `propext`, `Classical.choice`, and
`Quot.sound` in the trusted-boundary report.
