# N2 same-region restricted sublevel Gaussian tail

`N2RestrictedSublevelGaussianTail20260926.lean` proves two conditional, physical-region estimates for a probability prior `mu`, measurable nonnegative residual `rho`, and measurable `S`.

If `mu.real (S ∩ {rho ≤ t}) ≤ C t^q` for `0 < t ≤ delta/2`, the **actual integral on S** obeys

```text
∫_S exp(-rho²/(2 epsilon²)) dmu
  ≤ powerShellConstant(q) C epsilon^q
    + exp(-(delta/2)²/(2 epsilon²)).
```

For a sequence of physical tail regions `S N`, if the same bound holds with `C N → 0`, a fixed `N` makes the integral divided by `epsilon^q` smaller than any positive `eta` for all sufficiently small positive `epsilon`. The construction replaces the residual outside `S` by `delta` and applies the existing global shell theorem. It therefore neither sums cell-specific determinant/centre constants nor switches to a conditional prior.

Focused replay from the repository root:

```sh
lake env lean Research/NoiseSelectedRectification/N2RestrictedSublevelGaussianTail20260926.lean
```

The module also proves a **same-region converse at the matching scale**:
`mu.real (S ∩ {rho ≤ epsilon})` is at most `exp(1/2)` times the actual
Gaussian likelihood integral on `S`. Consequently the head selected by the
sublevel hypothesis has an eventual normalized sublevel tail as well as a
Gaussian tail. This confirms that a proposed likelihood-tail proof must
control residual-sublevel occupancy on the same physical tail; a zero-fibre
trace alone cannot certify it.

All four declarations pass and `#print axioms` reports only `propext`,
`Classical.choice`, and `Quot.sound`. The forward route remains a
**sufficient condition**, not the missing F-side producer: no theorem yet
derives `C N → 0` for the actual NSR-S promoted-cell tail from the intrinsic
`G_q` budget and canonical allocation. Consequently generic N2 and the
unrestricted posterior remain open.

Subsequent progress: the per-cell physical sublevel estimate and its
countable assembly have since been proved for an explicit F-derived
Gaussian-envelope coefficient. The whole-tail condition is still unproved
because summability or same-allocation owner-`G_q` control of that
coefficient has not been established; see
`N2_SELECTED_CELL_SUBLEVEL_FROM_GAUSSIAN_ENVELOPE_EVIDENCE_20260926.md`.
