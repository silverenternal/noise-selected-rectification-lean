# N1 owned compact tangent-cell atom evidence

Date: 2026-09-12

## Check

```text
lake env lean Research/NoiseSelectedRectification/P2N1OwnedCompactTangentCellAtom.lean \
  -o /tmp/P2N1OwnedCompactTangentCellAtom.olean
```

Result: exit code 0.  The file's `#print axioms` output is exactly
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.

## Scope

The proof obtains the existing owned open tangent ball, selects its half-radius,
and uses closed-ball compactness/Borelness plus monotonicity of ownership and
`ContDiffOn`.  It is a local N1 domain atom.  It does not close the fixed-level
area/coarea theorem or the G_q physical-cell bridge.
