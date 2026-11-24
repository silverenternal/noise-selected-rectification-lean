# R4 fixed-L normalized weighted-moment envelope evidence

Date: 2026-09-24

Registered module:
`R4FixedLNormalizedWeightedMomentEnvelope20260924.lean`.

Public declarations:

- `twoRootFloor_pos`;
- `H_pos`;
- `weightedNumerator_le_fullProfileEnvelope`;
- `normalized_weightedMoment_le_twoRootFloor_ratio`.

Validation commands:

```sh
lake build Research.NoiseSelectedRectification.R4FixedLNormalizedWeightedMomentEnvelope20260924
lake build FlowAArchitectureProofs
lake env lean scripts/NSRTrustedBoundary.lean
bash scripts/check_nsr_trusted_boundary.sh
```

The module is listed in `lakefile.lean` and imported by
`scripts/NSRTrustedBoundary.lean`.  Its printed closures must contain only
`propext`, `Classical.choice`, and `Quot.sound`; `sorryAx` and custom axioms
are not accepted.  The evidence is confined to the fixed-`L` ratio envelope.

On 2026-09-24, the focused module build passed (8,680 jobs). The subsequent
registered-tree `lake build FlowAArchitectureProofs` passed (9,883 jobs), and
the trusted-boundary replay checked 14,939 `VPSP` declarations. These replay
results verify registration and trust closure; they do not enlarge the
fixed-`L` mathematical scope.
