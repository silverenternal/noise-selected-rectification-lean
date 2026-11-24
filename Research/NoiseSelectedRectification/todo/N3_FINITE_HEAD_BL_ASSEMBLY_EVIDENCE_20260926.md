# N3 finite-head BL assembly evidence (2026-09-26)

The registered module `N3FiniteHeadBLAssembly20260926.lean` proves
`fullTubeNumerator_eq_finset_allocated_add_cemetery`.  Under the explicit
support premise

```lean
∀ i, i ∉ s → allocation.cell epsilon i = ∅
```

the actual countable reassembly theorem reduces exactly to a finite sum of
allocated cell numerators plus the literal cemetery numerator.  The proof uses
the already verified measurable disjoint allocation reassembly and `tsum_eq_sum`;
it introduces no posterior identity, no tail estimate, and no inferred support
condition.  Consequently it is valid finite-head middleware for the later BL
caller while the generic cross-cell tail remains an open premise.

Focused replay:

```text
lake env lean Research/NoiseSelectedRectification/N3FiniteHeadBLAssembly20260926.lean
```

The declaration reports only `propext`, `Classical.choice`, and `Quot.sound`.

The same module also proves
`tendsto_cemetery_of_eventually_finset_reassembly`: once the finite-head
identity holds eventually, convergence of the full numerator and each finite
cell contribution gives the cemetery-limit by finite-sum continuity and
subtraction.  This is the direct analytic handoff to the existing BL assembly;
it still requires the finite support identity and all cellwise limits from the
caller.
