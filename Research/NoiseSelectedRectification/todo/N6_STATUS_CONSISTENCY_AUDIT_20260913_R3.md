# N6/G1 ledger reference audit (2026-09-13, R3)

The ledger was scanned for every path-like backtick reference, including
prose updates after the tabular rows.  Before repair, four references were
stale: a missing Minea row-completion file and three wildcard/nonexistent N2 or
G2 names.  They were replaced by the existing primary-recovery file, the
reciprocal-Gram check log, the N2 budget blueprint, and the fixed-rank check
log respectively.

Re-run from the project root:

```text
all backtick path-like refs 107 missing 0
git diff --check  # passed
```

The repaired references do not change theorem or gate status.  G1-1 remains
`in_progress` in aggregate despite its recovered Minea source row; N6 remains
`pending`, with N3/N2 geometric and domination obligations outstanding.
