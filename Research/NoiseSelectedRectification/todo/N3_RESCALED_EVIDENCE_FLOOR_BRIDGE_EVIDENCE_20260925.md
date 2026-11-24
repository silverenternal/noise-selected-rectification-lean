# N3 rescaled evidence-floor bridge (2026-09-25)

`P2NSRSRescaledEvidenceFloorBridge20250925.lean` proves that the existing
F-derived minimum-normal-rank full-evidence floor gives an eventual positive
lower bound for the rescaled denominator
`rescaledTotalResidualEvidence data mu q epsilon`.

The theorem requires clean-stratum compatibility, local stratum ownership, the
Gaussian-compatible prior, and a nonempty zero fibre. It is a denominator
middleware result only: it does not prove convergence of the rescaled evidence,
identify its limit, or supply the missing physical allocation cell limits and
common `G_q` majorant.
