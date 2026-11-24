# Local Lean atom verification index (2026-09-12)

This index records focused checks for local atoms added while the global G2
bridge remains open. Each command was run from the repository root.

| File | Focused command | Result | Trusted axioms |
|---|---|---|---|
| `P2G2LocalNormalGramCertificate.lean` | `lake env lean Research/NoiseSelectedRectification/P2G2LocalNormalGramCertificate.lean -o /tmp/P2G2LocalNormalGramCertificate.olean` | exit 0 | `propext`, `Classical.choice`, `Quot.sound` |
| `P2N1FixedSliceCompactBorelAtom.lean` | `lake env lean Research/NoiseSelectedRectification/P2N1FixedSliceCompactBorelAtom.lean -o /tmp/P2N1FixedSliceCompactBorelAtom.olean` | exit 0 | `propext`, `Classical.choice`, `Quot.sound` |
| `P2N1FixedSliceTangentCellAtom.lean` | `lake env lean Research/NoiseSelectedRectification/P2N1FixedSliceTangentCellAtom.lean -o /tmp/P2N1FixedSliceTangentCellAtom.olean` | exit 0 | `propext`, `Classical.choice`, `Quot.sound` |
| `P2N1OwnedCompactTangentCellAtom.lean` | `lake env lean Research/NoiseSelectedRectification/P2N1OwnedCompactTangentCellAtom.lean -o /tmp/P2N1OwnedCompactTangentCellAtom.olean` | exit 0 | `propext`, `Classical.choice`, `Quot.sound` |
| `TerminalTwoScaleSchedule.lean` | `lake env lean Research/NoiseSelectedRectification/TerminalTwoScaleSchedule.lean -o /tmp/TerminalTwoScaleSchedule.olean` | exit 0 | `propext`, `Classical.choice`, `Quot.sound` |
| `VariableGaussianAnnulusSchedule.lean` | `lake env lean Research/NoiseSelectedRectification/VariableGaussianAnnulusSchedule.lean -o /tmp/VariableGaussianAnnulusSchedule.olean` | exit 0 | `propext`, `Classical.choice`, `Quot.sound` |
| `P2NSRSAreaSqueezeNeighborhood.lean` | `lake env lean Research/NoiseSelectedRectification/P2NSRSAreaSqueezeNeighborhood.lean -o /tmp/P2NSRSAreaSqueezeNeighborhood.olean` | exit 0 | `propext`, `Classical.choice`, `Quot.sound` |
| `P2BareCellEnvelope.lean` | `lake env lean Research/NoiseSelectedRectification/P2BareCellEnvelope.lean -o /tmp/P2BareCellEnvelope.olean` | exit 0 | `propext`, `Classical.choice`, `Quot.sound` |

These are local declarations only. They do not prove the nonlinear
fixed-slice area/coarea theorem, the global physical-cell `G_q` estimate, or
the generalized posterior law.

The new neighborhood and envelope modules, plus the four earlier local Gram
and compact-cell modules, are now default-library roots and trusted-boundary
imports. The final integrated build (`9135 jobs`) and boundary (`9776 VPSP
declarations`) exited 0; see `G0_reproducibility_log.md`.
