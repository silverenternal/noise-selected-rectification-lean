# N1/G2 fixed owned-source sharp restriction evidence (2026-09-25)

## Scope

`N1AffineUniformOwnedSourceSharpRestriction20260924.lean` composes two exact
registered facts on the same epsilon-independent set
`affineUniformCandidateUnion`:

1. the normalized sum of `affineUniformOwnedSourceMeasure` is the genuine
   residual posterior conditioned on that fixed union;
2. restriction and renormalization has sharp eventwise error equal to the
   original law's complement mass.

No translated-raw measure or epsilon-dependent candidate family is used.

## Sharp statement

At every positive noise level for which the fixed complement mass is below
one, every measurable event `S` satisfies

```text
|actualPosterior.real S - normalizedOwnedSource.real S|
  <= actualPosterior.real Uᶜ.
```

The measurable event `S = Uᶜ` attains equality exactly.  Thus the constant-one
complement bound is not merely an upper estimate for this pair of laws.

The existing fixed-candidate complement convergence implies that this entire
sharp certificate holds eventually as `epsilon -> 0+`.  For every fixed
measurable event, the corresponding normalized-owned-source error tends to
zero.

## Verification

From the repository root:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineUniformOwnedSourceSharpRestriction20260924.lean
```

All three exported axiom checks report only `propext`, `Classical.choice`, and
`Quot.sound`; no `sorryAx` appears.  No ledger, Lake configuration, or trusted
boundary file is changed.
