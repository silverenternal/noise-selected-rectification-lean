# P2/N1 owned compact tangent-cell atom (2026-09-18)

`P2N1OwnedCompactTangentCellAtom.lean` proves that, for a point in a literal
stratum and a supplied target-to-ambient linear isometry, one can shrink the
owned tangent ball to a positive-radius closed subball that is compact and
Borel, remains in the stratum under `inverseTangentSlice`, and inherits
`ContDiffOn` regularity.

The declaration has no `sorryAx`; it is registered in the lake manifest and
trusted-boundary import. This is still a domain/regularity atom: it does not
prove the physical image identity or Hausdorff/coarea formula, so G2-1 remains
`in_progress`.
