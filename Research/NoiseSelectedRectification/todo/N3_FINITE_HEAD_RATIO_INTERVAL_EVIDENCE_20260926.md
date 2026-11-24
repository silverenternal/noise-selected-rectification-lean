# N3 finite-head ratio interval evidence (2026-09-26)

`N3FiniteHeadRatioInterval20260926.lean` proves
`ratio_mem_Icc_of_finite_head_termwise_bounds`.  Given exact eventual finite-head
numerator and denominator reassemblies, termwise lower and upper bounds on every
retained cell and on the cemetery, and eventual positivity of the assembled
denominator, the assembled ratio is eventually in `Set.Icc c C`.

The proof composes the independently checked lower and upper ratio adapters and
uses only eventual-filter reasoning.  Focused replay:

```text
lake env lean Research/NoiseSelectedRectification/N3FiniteHeadRatioInterval20260926.lean
```

passes with the trusted axioms `propext`, `Classical.choice`, and `Quot.sound`.
The theorem is analytic middleware.  It does not provide physical allocation
images, normal-coordinate transport, common physical `G_q` domination, support,
or cemetery estimates; all such hypotheses remain caller obligations.
