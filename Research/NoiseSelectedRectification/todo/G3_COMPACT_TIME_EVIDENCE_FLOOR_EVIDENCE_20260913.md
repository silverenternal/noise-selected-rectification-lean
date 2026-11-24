# Fixed-noise compact-time evidence floor: verified result

`P3CompactTimeEvidenceFloor.lean` contains three kernel-checked theorems:

- `continuous_evidence` derives time continuity of the actual likelihood
  integral from pointwise time continuity of the energy and domination by
  the integrable constant one.
- `exists_pos_evidence_floor` derives `δ > 0` with `δ ≤ evidence ε t` for
  all `t` in any compact time set. For a nonempty set it takes the attained
  minimum of the actual continuous evidence and uses its proved positivity.
  For the empty set it selects `δ = 1` and discharges the bound vacuously.
- `exists_normalizedWeight_bound` derives `C > 0` with
  `0 ≤ normalizedWeight μ E ε t x ≤ C` simultaneously for all spatial
  points and all times in that compact set. The constructed bound is `1/δ`,
  using the actual likelihood upper bound of one. Under the probability
  prior this constant is an integrable dominating function.

Hypotheses are exactly a probability prior, spatial measurability and
everywhere nonnegativity of energy, and pointwise time continuity. No
topology or Borel-space hypothesis on the spatial type is needed. No
evidence lower bound or normalized-weight majorant is assumed.

Focused check from repository root:

```text
lake env lean Research/NoiseSelectedRectification/P3CompactTimeEvidenceFloor.lean \
  -o /tmp/P3CompactTimeEvidenceFloor.olean
```

Exit 0. `todo/G3_COMPACT_TIME_EVIDENCE_FLOOR_CHECK_20260913.log` records all
three `#print axioms` outputs: only `propext`, `Classical.choice`, and
`Quot.sound`. No preceding module or integration configuration was edited.

The noise parameter is fixed before the existential bounds: both `δ` and
`C` may depend on ε and the compact time set. The physical interpretation
uses ε > 0. The Lean statements also hold at ε = 0 by the existing
totalised likelihood definition, which then reduces to the prior; this
is not a limit as ε tends to zero. No zero-noise uniform bound, time
derivative, or limiting PDE is established, and G3's PDE gate is unchanged.
