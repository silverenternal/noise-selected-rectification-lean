# N1 global assembly boundary evidence (2026-09-24)

## Lean atom

`N1GlobalAssemblyBoundary20260924.lean` proves:

- `one_integrableOn_each_integer_centered_compact_cell`: the constant real
  density `1` is integrable on every compact cell
  `closedBall (n : ℝ) 1`, for `n : ℤ`;
- `one_not_integrableOn_univ`: the same density is not integrable on all of
  `ℝ` with Lebesgue volume.

This is a kernel-checked countermodel to the inference from countably many
local compact-cell integrability facts to an unqualified global conclusion.
It uses only standard finite compact-ball measure and `Real.volume_univ = ∞`.

## Consequence for N1

The local N1 result remains valid and useful.  It cannot by itself prove a
noncompact global actual-slice integral, nonlinear tube/coarea formula,
canonical charge transport, or posterior limit.  The exact missing producer
is a **summable global charge bound for the same allocated cells**.  The
already registered consumer
`P2NSRSCanonicalSliceTailTransfer.uniformTail_of_local_canonicalSliceCharge_bound`
can consume such a bound; it does not manufacture it.

## Replay

```sh
lake build Research.NoiseSelectedRectification.N1GlobalAssemblyBoundary20260924
lake env lean scripts/NSRTrustedBoundary.lean
bash scripts/check_nsr_trusted_boundary.sh
```

The focused atom build passed before registration.  The full replay is run
only after registration with the shared boundary harness.
