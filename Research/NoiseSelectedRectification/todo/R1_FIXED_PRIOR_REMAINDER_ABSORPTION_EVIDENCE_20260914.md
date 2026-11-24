# R1 fixed-prior remainder absorption evidence

`R1FixedPriorRemainderAbsorption.lean` connects the previously separate
baseline, early-prefix, and reindexed later-tail estimates for the actual
fixed prior numerator.  Its Lean-checked endpoint is:

```text
rawEvidence n <= selectedMass n + competingMassUpper n
```

The constants agree exactly with the existing posterior-sharpness bridge:

```text
competingMassUpper n = 3 * exp (-scale n) + 2 * exp (-2 * scale n).
```

The proof uses the already checked baseline bound `2 * exp (-scale n)`,
absorbs the early prefix `n * exp (-(7 * scale n / 4))` into one further
`exp (-scale n)`, and bounds the reindexed later tail by
`2 * exp (-2 * scale n)`.  The latter uses the proved strict scalar estimate
`sum_j exp (-j) < 2`.

Consequently the module also proves the actual normalized singleton result:

```text
Tendsto (fun n => selectedPosteriorMass n (rawEvidence n)) atTop (nhds 1).
```

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/R1FixedPriorRemainderAbsorption.lean
```

The command exits `0`; each printed declaration has only `propext`,
`Classical.choice`, and `Quot.sound` in its axiom audit.

This is a result about the explicit fixed prior with a continuous component
and fixed separated Dirac spikes.  It does not apply to the Gaussian-prior
class in NSR-S and supplies neither a Gaussian-prior counterexample nor a
general posterior-selection theorem.
