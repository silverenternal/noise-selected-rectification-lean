# N3 Spec-to-finite-head omitted-tail caller (2026-09-26)

`P2N3SpecFiniteHeadTailCaller20260926.lean` adds `OmittedTailCertificate` and `exists_finset_eventually_omitted_lt_of_spec`.

The certificate explicitly requires each noise-dependent physical subcell to be contained in the fixed `PhysicalMajorant.Spec` cell, and requires the observable omitted-head term to be nonnegative and bounded (after `ENNReal.ofReal`) by the normalized `g / profileScale` tail. The theorem then applies `exists_finset_uniform_normalized_tail_lt` from the `Spec` to produce one finite head whose omitted term is eventually below any positive real threshold in the filter `𝓝[>] 0`.

This is a genuine caller bridge: the `Spec` supplies only the normalized tail. The observable-to-tail inequality, physical subcell containment, cemetery term, cellwise limits, and allocation/image transport remain hypotheses. No epsilon-dependent physical mass estimate is inferred automatically.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/P2N3SpecFiniteHeadTailCaller20260926.lean
```

The declaration has no `sorryAx`; its reported proof dependencies are `propext`, `Classical.choice`, and `Quot.sound`.
