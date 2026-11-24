# N1 local-to-global measure comparison evidence

`P2LocalMeasureComparison.lean` proves
`measure_le_smul_of_countable_measurable_cover`: for arbitrary measures μ ν,
measurable S, measurable countable cover U_n, and a local inequality on every
measurable B ⊆ U_n, it derives μ(S) ≤ c ν(S). The proof explicitly
constructs B_n = S ∩ (U_n \ ⋃ j<n,U_j), proves pairwise disjointness, covers S
using the least cover index, and applies countable additivity plus ENNReal
`tsum` monotonicity. It does not assert a nonlinear area formula.

Check: `lake env lean Research/NoiseSelectedRectification/P2LocalMeasureComparison.lean`
Final verified run: exec session `60666`, terminal `exit_code: 0`,
with log `todo/N1_LOCAL_MEASURE_COMPARISON_CHECK_20260913.log`.
`#print axioms` reports exactly `propext`, `Classical.choice`, `Quot.sound`.
SHA-256: `e8bbd2566e6619f35571834894ae6130efe862ce814b580ae9be080bf3b2cd13`.

Validation correction: the first report incorrectly treated empty initial
process output as successful completion and failed to inspect `session_id`.
That initial source had syntax/type errors and was not valid evidence.
The final run above follows explicit repairs and a polled terminal exit,
replacing the invalid initial claim. The blueprint write was also recovered
at this point after its earlier tool batch failed, as documented in the
blueprint. Only the final hash and terminal run support `passed` for this
local theorem.
