# G1-2/G2-2 off-fibre ambient Gaussian-tail atom

Date: 2026-09-15

Status: **passed as a conditional ambient-remainder tail atom.** It gives a
direct, quantitative sufficient condition for an off-fibre remainder and
does not promote G1-2 or G2-2.

## Kernel-checked statement

`P2NSRSInternalRemainderGaussianTail.lean` proves
`exists_offFibre_remainder_polynomial_tail`.  Under the existing clean NSR-S
geometry, local ownership, Gaussian probability prior, and nonempty zero
fibre, Lean derives a minimum normal rank `q`, constants `C > 0` and
`epsilon0 > 0`, and the following implication for every `a > 0` and every
ambient set family `remainder epsilon`:

```text
for 0 < epsilon <= epsilon0,
remainder epsilon subset
  {z | epsilon * sqrt(2 * (q + a) * log(epsilon^{-1})) <= ||residual z||}

implies
posterior(remainder epsilon) <= C * epsilon^a,
and posterior(remainder epsilon) tends to zero.
```

The target is the actual `residualPosteriorMeasure`, not a chart measure or
a reassembled numerator.  The proof obtains the threshold tail from
`exists_minimumRank_actualPosterior_contraction_rate`, then uses measure
monotonicity.  The remainder is not required to be measurable, allocated,
normal-saturated, or assigned a slice charge.

## What this can discharge

This is an independent G1-2/G2-2 successor when a proposed ambient
off-fibre remainder comes with a *derived* logarithmic residual barrier.
For example, a model-specific argument which proves the displayed inclusion
can discard that remainder at any requested polynomial error order before
the physical-cell reassembly.  No final physical reassembly is assumed by
the atom.

The condition is quantitatively sharper than a fixed residual gap: a fixed
gap implies it eventually because the threshold tends to zero, while the
displayed condition permits a noise-dependent remainder whose residual lower
bound also shrinks at the stated rate.

## Boundary against the current generic route

Current NSR-S allocation interfaces do not derive this threshold inclusion.
The kernel-checked `P2InternalRemainderGapObstruction` has a positive-volume
least-index cell `D1` with empty own zero trace and an escaping sequence in
`D1` whose residual tends to zero.  Hence its fixed internal cell cannot be
contained in any strictly positive residual superlevel set, including the
logarithmic threshold for sufficiently small positive noise.  The model is
not asserted to instantiate every NSR-S hypothesis; it rules out deriving
the new barrier from generic open-cover/least-index/empty-trace data alone.

Therefore this result closes neither the missing physical redistribution nor
the single-charge `G_q` comparison.  It is usable only after a concrete NSR-S
construction proves the barrier for its own residual remainder.

## Verification

From repository root:

```sh
lake env lean Research/NoiseSelectedRectification/P2NSRSInternalRemainderGaussianTail.lean
lake build Research.NoiseSelectedRectification.P2NSRSInternalRemainderGaussianTail
lake env lean scripts/NSRTrustedBoundary.lean
```

The focused replay reports only `propext`, `Classical.choice`, and
`Quot.sound` for the exported declaration.  Source SHA-256 at creation:

```text
b69faba7f6e3d80a80388181c0f58b05cff8a844081bf8509aeff9b232fea5a1
```
