# R1 fixed-prior later-tail evidence

`R1FixedPriorLaterTail.lean` provides a checked, axiom-audited interface:

```text
summable_exp_neg_offset
summable_laterAtomEvidence n
laterAtomTail_le_exp_envelope_tsum n
atomEvidence_prefix_add_laterAtomTail n
```

The last theorem is the exact `n + 1` reindexing identity.  The bound retains
the finite positive constant `sum_j exp(-j)` instead of replacing it by an
unverified numerical constant.  This is enough to factor every later-tail
estimate as `O(exp(-2 * scale n))` once the independent constant is named.

Audit boundary for all four declarations is only `propext`,
`Classical.choice`, and `Quot.sound`.
