# R1-S fixed-prior residual sharpness and publication audit

## Decision

**Mathematical status: passed for the deliberately weak atomic-prior class.**
There is one fixed probability prior, one fixed smooth residual, and a
positive noise sequence for which the posterior residual has the exact
order `epsilon * sqrt(log(1 / epsilon))` along that sequence. In particular,
a linear evidence lower bound alone cannot imply either `O_P(epsilon)` or
`o_P(epsilon * sqrt(log(1 / epsilon)))` residual contraction.

**NSR-S status: not addressed.** The prior in this construction has atoms
and is compactly supported. It is not an instance of
`GaussianPriorCompatibility`, which requires an everywhere Gaussian-weighted
Lebesgue density. Thus this result neither proves optimality of
`P2NSRSResidualContractionRate` under its NSR-S hypotheses nor supplies a
counterexample to an `O_P(epsilon)` theorem with additional geometric or
Gaussian-prior assumptions.

**Publication status: retired as a high-originality lead.** The mechanism is
an elementary sparse-atom posterior construction. No primary-source
non-subsumption audit has been carried out, and this document makes no
priority, novelty, or Q2-publication claim. Its appropriate role is an
assumption-boundary/sharpness proposition in a larger paper.

## Fixed construction

For `n >= 0`, put

```text
s_n = 4^(n+1),                 a_n = exp(-s_n),
b_n = exp(-s_n/2),            B = sum_{k >= 0} b_k,
nu = Lebesgue measure restricted to [0,1],
mu = (nu + sum_{k >= 0} b_k delta_{a_k}) / (1+B),
r(x) = x,
epsilon_n = sqrt(2) exp(-s_n) / sqrt(s_n).
```

`mu` and `r` are chosen once and do not depend on `n` or on a noise event.
The likelihood is

```text
L_epsilon(x) = exp(-r(x)^2 / (2 epsilon^2)).
```

The actual posterior is the ordinary likelihood tilt

```text
Pi_n(A) = integral_A L_{epsilon_n} dmu / integral L_{epsilon_n} dmu.
```

The unnormalised numerator prior is used in the Lean files; its common finite
normalising factor cancels from this quotient.

## Evidence floor

For every `0 < epsilon <= 1`, integration of the continuous component on
`[0,epsilon]` gives

```text
integral L_epsilon dmu >= exp(-1/2) epsilon / (1+B).
```

This is a derived linear floor for one fixed prior. It is not an assumed
normalising lower bound and does not use an epsilon-dependent prior.

## Posterior selection calculation

Write `w_n` for the selected atom's *unnormalised* likelihood mass. Direct
substitution gives

```text
w_n = b_n L_{epsilon_n}(a_n) = exp(-3 s_n / 4).
```

The four actual evidence components obey

```text
continuous baseline                   <= 2 exp(-s_n),
atoms k < n                            <= exp(-s_n),
selected atom                          =  exp(-3 s_n/4),
atoms k > n                            <= 2 exp(-2 s_n).
```

Consequently the raw evidence `Z_n` satisfies

```text
Z_n <= w_n + 3 exp(-s_n) + 2 exp(-2s_n),
```

and hence

```text
Pi_n({a_n}) >= 1 / (1 + 3 exp(-s_n/4) + 2 exp(-5s_n/4)) -> 1.
```

This is an actual full-evidence estimate: the continuous part and every
atom are included. It is not a selected-cell conditional estimate.

## Sharp scale

There is an exact elementary identity

```text
log(epsilon_n^(-1)) = s_n + (log s_n - log 2)/2,

a_n / (epsilon_n sqrt(log(epsilon_n^(-1))))
  = 1 / sqrt(2 + (log s_n - log 2)/s_n).
```

Since `s_n -> infinity` and `log(s_n)/s_n -> 0`, it follows that

```text
a_n / (epsilon_n sqrt(log(epsilon_n^(-1)))) -> 1/sqrt(2).
```

Thus, for every fixed `0 < c < 1/sqrt(2)`, the selected point is eventually
in the tail event

```text
{|r| >= c epsilon_n sqrt(log(epsilon_n^(-1)))}.
```

Because its posterior mass tends to one,

```text
Pi_n{|r| >= c epsilon_n sqrt(log(epsilon_n^(-1)))} -> 1.
```

Equivalently, within the class of arbitrary fixed probability priors with a
linear evidence floor, no theorem can replace the general logarithmic scale
by `o(epsilon sqrt(log(1/epsilon)))`. The same construction gives the
stronger already-formalised failure of `O_P(epsilon)`, since
`a_n / epsilon_n = sqrt(s_n)/sqrt(2) -> infinity`.

The assertion is deliberately only an order statement: it does not identify
the best universal constant in any upper bound, and it does not say that the
specific coefficient used by `P2NSRSResidualContractionRate` is sharp.

## Lean evidence and boundary

The following focused command was rerun from the repository root on
2026-09-14 and exited successfully:

```text
lake env lean Research/NoiseSelectedRectification/R1FixedPriorRemainderAbsorption.lean \
  -o .lake/build/lib/lean/Research/NoiseSelectedRectification/R1FixedPriorRemainderAbsorption.olean
```

It checks the full raw-evidence decomposition and the following terminal
bridge in `VPSP.R1FixedPriorRemainderAbsorption`:

```text
rawEvidence_le_selected_add_competingMassUpper
tendsto_selectedPosteriorMass_actual_one
```

The rerun printed only `propext`, `Classical.choice`, and `Quot.sound` for
the selected declarations. Supporting kernel-checked declarations include:

- `exists_fixedPrior_evidence_floor`;
- `selected_atom_likelihood_mass`;
- `rawEvidence_eq_baseline_add_atom_tsum`;
- `baselineEvidence_le_two_exp_scale`;
- `earlier_atomEvidence_prefix_absorbed`; and
- `laterAtomTail_le_two_exp_two_scale`.

The final conversion of the quotient notation to the displayed setwise
posterior formula, and the `1/sqrt(2)` logarithmic-ratio limit above, are
written analytic consequences of the fixed definitions in this audit. They
are not presently standalone Lean declarations. The existing Lean theorem
does prove the quotient's convergence and the selected residual/noise ratio
diverges; this document does not overstate that coverage.

## Required ledger wording

When the parent ledger is synchronised, R1-S should be described as
`passed (weak fixed-prior sharpness)` with this scope sentence:

> A fixed continuous-plus-Dirac probability prior and fixed identity residual
> have a derived linear evidence floor while the actual selected posterior
> mass concentrates at residual order `epsilon sqrt(log(1/epsilon))` along a
> sequence. This is an assumption-boundary result outside
> `GaussianPriorCompatibility`; it does not settle NSR-S rate optimality or
> publication priority.

Do not label the parent R1/NSR-S rate theorem as sharp or completed on the
basis of this witness.
