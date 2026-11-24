# R7 exact critical-root selection evidence

**Status:** verified by focused Lean replay; global registration delegated to
the root integration pass.

[`R7CriticalRootSelection20260924.lean`](../R7CriticalRootSelection20260924.lean)
proves:

- existence of a nonnegative exact critical root for every `L ≥ 0`;
- a selected sequence `criticalRootSequence : ℕ → ℝ`;
- pointwise nonnegativity and the exact equation
  `scalarLogTailPhase 1 n (1/2) (criticalRootSequence n) = 0`;
- uniqueness among nonnegative roots;
- the combined certificate consumed by downstream R7 critical theorems.

Focused replay:

```text
lake env lean Research/NoiseSelectedRectification/R7CriticalRootSelection20260924.lean
```

exited `0`.  All printed declarations depend only on `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` appears.

No global registration, trusted-boundary file, or ledger was modified in this
agent pass.

## 05 integration replay

Registered target builds and the full trusted-boundary replay passed. The
consolidated replay checked 15,128 `VPSP` declarations; coverage was 565 cited
/ 1,261 closure sources / 0 missing / 0 uncovered, and `git diff --check`
passed.

