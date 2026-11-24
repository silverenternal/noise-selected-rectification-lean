# R1 fixed-prior earlier-atoms evidence

`R1FixedPriorEarlierAtoms.lean` supplies four Lean-checked declarations:

```text
four_mul_scale_le_of_lt
scale_le_earlier_likelihood_exponent
earlier_atomEvidence_le_exp_scale
earlier_atomEvidence_prefix_le
```

For every `k < n`, the third declaration proves directly from the actual
`residualLevel`, `noiseLevel`, and fixed `spikeWeight` that

```text
atomEvidence n k <= exp (-scale n).
```

A second checked exponent theorem strengthens this to

```text
atomEvidence n k <= exp (-(7 * scale n / 4)).
```

The fourth sums this over `Finset.range n`:

```text
sum_(k<n) atomEvidence n k <= n * exp (-scale n).
```

The matching strengthened prefix bound with `exp (-(7 * scale n / 4))` is
also checked.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/R1FixedPriorEarlierAtoms.lean \
  -o .lake/build/lib/lean/Research/NoiseSelectedRectification/R1FixedPriorEarlierAtoms.olean
```

The check exits `0`.  The printed axiom audit for all four declarations is
only `propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx`.

The result is deliberately local to the atomic fixed-prior construction. It
does not establish the full raw-evidence bound, posterior concentration, or
Gaussian-prior compatibility.
