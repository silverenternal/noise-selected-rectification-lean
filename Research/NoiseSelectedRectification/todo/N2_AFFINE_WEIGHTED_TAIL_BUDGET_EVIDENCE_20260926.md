# N2 bounded weighted allocated tail budget (2026-09-26)

`N2AffineWeightedTailBudget20260926.lean` adds two kernel-checked envelope
lemmas. For a typed `P2NSRSPhysicalMajorant.Spec`, if an index weight is
uniformly bounded by finite `C`, then some finite head has weighted
`allocatedMass` complement below every positive ENNReal tolerance. The second
lemma transports the same common head uniformly to any parameter-indexed family
whose cellwise masses are bounded by `P.allocatedMass`.

The proof uses only `Spec.summable` and `ENNReal.tendsto_tsum_compl_atTop_zero`;
it does not infer compactness, physical image identification, Hausdorff/coarea
transport, or epsilon-dependent likelihood domination. Thus it is a genuine
weighted-tail consumer and preserves the unresolved N2 caller premises.

Verification:

```sh
lake env lean Research/NoiseSelectedRectification/N2AffineWeightedTailBudget20260926.lean
```

passes with no `sorryAx` (only the standard `propext`, `Classical.choice`, and
`Quot.sound` axioms).
