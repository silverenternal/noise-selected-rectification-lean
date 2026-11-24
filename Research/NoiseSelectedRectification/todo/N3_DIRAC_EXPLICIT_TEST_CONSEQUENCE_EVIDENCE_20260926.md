# N3 explicit Dirac test consequence evidence (2026-09-26)

Module: `N3DiracExplicitTestConsequence20260926.lean`

The theorem
`VPSP.N3DiracExplicitTestConsequence20260926.tendsto_integral_test_to_eval_of_dirac`
extracts the observable statement from a bounded-Lipschitz convergence claim:
if `law` converges in the project BL predicate to `Measure.dirac x`, then for
every unit bounded-Lipschitz `test`,

```text
Tendsto (fun epsilon => ∫ y, test y ∂law epsilon)
  (𝓝[>] 0) (𝓝 (test x)).
```

The proof rewrites the target Dirac integral with `integral_dirac'`.  It does
not prove the BL convergence premise or any geometric/transport estimate.
The companion theorem
`tendsto_integral_const_one_of_dirac` discharges the unit bounded-Lipschitz
conditions for the constant-one test and yields convergence of total mass to
`1`.

Verification: `lake env lean Research/NoiseSelectedRectification/N3DiracExplicitTestConsequence20260926.lean`.
The focused build reports only `propext`, `Classical.choice`, and `Quot.sound`;
no `sorryAx` is present.
