# P2 near-level frozen Gram disposition

`P2NSRSNearLevelFrozenGramInterface.lean` was replayed with
`lake env lean`. The file elaborates, but several declarations depend on
`sorryAx`, including the near-level stratum intersection and zero-fibre
reassembly claims. It is therefore excluded from `lakefile.lean` and
`NSRTrustedBoundary.lean`; no parent G1/G2 gate is promoted from it.
