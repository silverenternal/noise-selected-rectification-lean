# G1-2 separation attempt (2026-09-12)

## Result of the attempt

The initial rescaling argument did not prove strict separation. A later
kernel-checked theorem in `P2BareCellEnvelope.lean` now proves that an
unrestricted summable cell envelope is equivalent to finite mass on a
countable measurable partition. Evidence and the precise definition are in
`G1_BARE_CELL_ENVELOPE_EVIDENCE_20260912.md`.

The bare-envelope strict-separation route is therefore **failed**; the
comparison with an actual geometry-prescribed physical majorant remains open.
The periodic finite-budget witness and the escaping posterior witness do not
settle that latter comparison.

## Why the toy rescalings do not work

`2^n m_n` need not diverge for positive summable masses (take `m_n=4^-n`).
`2^-n m_n` need not be summable for a divergent sequence (take `m_n=4^n`).
Even an explicitly divergent upper bound `m_n+1` proves only that a bad
majorant can be chosen. It does not disprove existence of a finite one.

The bounded sequence `2^-n m_n/(1+m_n)` is summable for nonnegative finite
`m_n`, but generally undercounts and so fails domination. These corrections
replace the earlier unjustified convergence/divergence assertions.

## Next obligation

Specify the actual charts, ownership/coverage, physical integrand comparison
and uniform small-noise constants. The normalized likelihood and live
Jacobian restrictions are mathematical content; a freely chosen measurable
envelope does not encode them. G1-2 stays `in_progress`.
