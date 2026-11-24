# N3 ratio denominator positive gate evidence (2026-09-26)

## Scope

`N3RatioDenominatorPositiveGate20260926.lean` closes a narrow analytic
interface for the N3 ratio/cemetery assembly.  If the assembled finite-head
denominator limit `D` is strictly positive, then the actual denominator is
eventually above `D/2`.  The companion theorem packages this floor with the
existing finite-head ratio convergence theorem.

## Formal declarations

- `VPSP.N3RatioDenominatorPositiveGate20260926.eventually_denominator_ge_half_of_tendsto_pos`
- `VPSP.N3RatioDenominatorPositiveGate20260926.ratio_tendsto_with_eventual_denominator_floor`

The auxiliary `assembled_denominator_pos_of_nonnegative_head` derives strict positivity from one positive finite-head cell and nonnegative remaining terms.

The ratio theorem still requires eventual numerator/denominator identities,
all finite-cell and cemetery limits, and `D ≠ 0`; the new gate additionally
requires `0 < D`.  It proves no physical image, cell transport, cemetery
estimate, tail domination, or generic NSR-S theorem.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/N3RatioDenominatorPositiveGate20260926.lean
```

Result: success.  `#print axioms` reports only Lean's standard
`propext`, `Classical.choice`, and `Quot.sound`.

Registered in `lakefile.lean`; full build and transitive trusted-boundary /
coverage checks remain required by the parent execution ledger.
