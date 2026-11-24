# N1 certified-allocation exact principal producer evidence (2026-09-25)

Scope is the active second-stage N1/G2 programme only. QTDS, the former JMAA
submission, R4 and R7 are preceding-stage archives and contribute zero.

`N1CertifiedAllocationExactPrincipalProducer20260925.lean` proves the exact
same-cell inequality

```text
allocatedPrincipalCharge i <= allocatedGqCharge i.
```

The proof uses the owner stratum's `withDensity` integral on the literal
certified tangent cell and ambient-cell intersection, followed by the owner
term's inclusion in the single summed intrinsic `G_q` measure. It never
charges a cell to an entire stratum mass.

The theorem `exists_certifiedAllocation_with_exactOwnedPrincipalCells`
constructs the needed allocation and middleware rather than assuming them.
Its radius is the minimum of the refined-area and weighted-area certificate
radii, so the same cells retain ownership, dimension compatibility and the
weighted area formula.

Focused verification:

```bash
lake env lean Research/NoiseSelectedRectification/N1CertifiedAllocationExactPrincipalProducer20260925.lean
```

passed. The three printed theorems depend only on `propext`,
`Classical.choice`, and `Quot.sound`; there is no `sorryAx`.
