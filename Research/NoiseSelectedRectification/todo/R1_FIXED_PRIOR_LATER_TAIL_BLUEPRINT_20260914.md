# R1 fixed-prior later-tail blueprint

## Scope

The fixed-prior construction has a selected atom at index `n`.  This atom
closes only the strictly later part of its atomic evidence series.  It does
not estimate the earlier indices, normalize a posterior, or make a claim
about the Gaussian-prior NSR-S theorem.

## Atomic interface

For every `n,j`, the existing checked result is

```text
atomEvidence n (n + 1 + j) <= exp (-2 * scale n) * exp (-j).
```

The new module must establish:

1. `j |-> exp (-j)` is summable;
2. the shifted later evidence is summable by nonnegative comparison;
3. its `tsum` is at most the corresponding exponential `tsum`;
4. the original atomic `tsum` is exactly a finite prefix through `n` plus
   the shifted tail.

This leaves the separate earlier-index suppression atom as an explicit next
obligation.
