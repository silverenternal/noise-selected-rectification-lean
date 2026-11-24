# R7 physical-to-escape `L1` interface evidence

**Status:** verified by focused Lean replay; global registration delegated to
the root integration pass.

[`R7PhysicalEscapeL1Interface20260924.lean`](../R7PhysicalEscapeL1Interface20260924.lean)
proves four atoms:

1. at every positive escape scale, the explicit escape-density half-`L1`
   error is at most the literal physical posterior/candidate half-`L1` error;
2. at each exact moving manuscript scale, that error is bounded by the
   equation-(49) post-root tail divided by `scalarEquation49K`;
3. at the exact moving manuscript scale along critical successors, this
   escape-density error tends to zero;
4. for the constructed canonical critical-root sequence, the same convergence
   holds with no external root/nonnegativity assumptions.

Focused replay:

```text
lake env lean -o .lake/build/lib/lean/Research/NoiseSelectedRectification/R7CriticalRootSelection20260924.olean \
  Research/NoiseSelectedRectification/R7CriticalRootSelection20260924.lean
lake env lean Research/NoiseSelectedRectification/R7PhysicalEscapeL1Interface20260924.lean
```

exited `0`.  All four printed declarations depend only on `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` appears.

The proof composes existing registered atoms and adds no axioms.  It does not
modify `lakefile.lean`, `scripts/NSRTrustedBoundary.lean`, or the global
ledger in this agent pass.

## 05 integration replay

Registered target builds and the full trusted-boundary replay passed. The
consolidated replay checked 15,128 `VPSP` declarations; coverage was 565 cited
/ 1,261 closure sources / 0 missing / 0 uncovered, and `git diff --check`
passed.
