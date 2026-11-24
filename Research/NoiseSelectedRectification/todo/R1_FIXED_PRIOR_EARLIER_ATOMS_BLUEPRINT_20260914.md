# R1 fixed-prior earlier-atoms blueprint

At the selected noise `epsilon_n`, the atoms with `k < n` are the only
remaining finite-prefix contribution in the actual evidence decomposition.
This atom works entirely with the existing fixed sequences:

```text
s_n = 4^(n+1),   a_k = exp(-s_k),
epsilon_n = sqrt(2) exp(-s_n) / sqrt(s_n).
```

The checked local targets are:

1. `k < n` implies `4 s_k <= s_n`;
2. the actual likelihood exponent satisfies
   `s_n <= a_k^2 / (2 epsilon_n^2)`;
3. hence `A_(n,k) <= exp(-s_n)`;
4. summing the literal finite prefix gives
   `sum_(k<n) A_(n,k) <= n exp(-s_n)`.

The same calculation is also carried out with its first nontrivial numerical
gain: `a_k^2 / (2 epsilon_n^2) >= 7 s_n / 4`, and therefore the prefix is at
most `n exp(-7 s_n / 4)`.

This is a genuine early-index suppression statement.  It does not yet prove
the sharper numerical prefix bound needed for
`rawEvidence <= selectedMass + competingMassUpper`: the remaining task is to
absorb the explicit finite factor `n` into the checked `exp(-7 s_n / 4)`
scale and then align constants with the candidate bound.
