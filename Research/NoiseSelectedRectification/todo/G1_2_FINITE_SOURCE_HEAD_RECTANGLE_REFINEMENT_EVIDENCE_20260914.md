# G1-2 finite source-head rectangle refinement evidence

Status: **passed as the finite Borel reassembly atom; no charge or coarea
claim is made.**

`P2NSRSFiniteSourceHeadRectangleRefinement.lean` refines the existing
`nearLevelAllocatedSourceHead` relative to a supplied finite Borel family of
local rectangles.  The theorem
`finite_sourceHead_refines_to_disjoint_borel_rectangles` takes a family
`rectangle : Nat -> Set ambient`, a cutoff `N`, Borel certificates, an
explicit finite-support certificate `N <= n -> rectangle n = empty`, and a
cover of the already-promoted source head.  It constructs the pieces

```text
nearLevelAllocatedSourceHead inter disjointifyCover rectangle n.
```

It proves all of the following:

- every piece is Borel;
- pieces are pairwise disjoint;
- each piece remains a subset of its assigned local rectangle;
- every piece at index `n >= N` is empty; and
- the finite union over `Finset.range N` equals the source head exactly.

The equality is literal rather than merely almost everywhere.  Thus it is a
valid reassembly relative to the promoted allocation and can later be used in
an a.e. formulation without changing sets.

Validation from the Lake root on 2026-09-14:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSFiniteSourceHeadRectangleRefinement.lean
```

exited zero.  The printed transitive axiom report was exactly:

```text
propext, Classical.choice, Quot.sound
```

The source SHA-256 is
`b867e7129e10451f0a17435e2151735b08f5243171b5a90ab4d374e18b0c3ade`.
After registration as a Lake root and trusted-boundary required module, the
2026-09-14 project replay built 2,964 jobs and the aggregate boundary check
covered 11,164 `VPSP` declarations successfully.

## API boundary

The existing local physical-rectangle theorem
`P2ActualPhysicalChargePrelude.exists_actualPhysicalRectangle_eventually_mass_le_sliceCharge`
is pointwise existential: for each literal clean-stratum point it produces a
rectangle.  No existing Lean API turns those witnesses into a finite Borel
rectangle cover of an ambient `nearLevelAllocatedSourceHead`.  Consequently
the new theorem makes precisely that finite-cover statement a premise.  It
does not assert that the premise follows from current geometry, nor does it
assert a slice charge estimate, a normal-fibre COV formula, or a posterior
bound.
