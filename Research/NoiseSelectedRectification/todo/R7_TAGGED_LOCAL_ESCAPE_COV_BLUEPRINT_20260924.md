# R7 tagged local escape CoV: atomic blueprint

**Status:** `passed` for the exact square/sign base reference; conventional posterior and TV gates remain open.

## Exact obligation

Construct the literal family required by
`R7SigmaFiniteExhaustionReassembly20260924.R7PositiveWindowTransport`:

```lean
∀ n,
  Measure.map (escapeBaseMap A)
    (r7TaggedSquareSignReference.restrict
      ((escapeBaseMap A) ⁻¹' positiveEscapeWindow n)) =
  (escapePositiveReference.withDensity (escapeSquareLogDensity A)).restrict
    (positiveEscapeWindow n)
```

for `A > 0`. The proof must use the actual pushed square/sign reference, retain both Boolean
branches, and cross the origin-touching `Ioc` windows. It must not replace a map equality with
an equality of masses or a certificate hypothesis.

## Implemented route

1. Use the raw-origin square CoV and direct scalar logarithmic CoV already registered for each
   `c > 0`.
2. Prove exactly that the preimage of `univ × Ioc 0 c` through
   `escapeBaseMap A ∘ squareSignMap` is the disjoint union of the positive and negative raw
   square source windows `Ioc 0 (unescapeScalar A c)`.
3. Push each branch into its Boolean tag and identify the candidate target with
   `Measure.count.prod ((volume.restrict (Ioi 0)).withDensity scalarEscapeSquareLogDensity)`.
   This is the required count×Lebesgue density algebra, not an informal branch count.
4. Reassemble the two tag restrictions; handle `n = 0` directly as the empty window.
5. Instantiate the literal transport structure and apply its existing countable-exhaustion
   theorem.

## Scope boundary

The resulting global equality is only

```lean
Measure.map (escapeBaseMap A) r7TaggedSquareSignReference =
  escapePositiveReference.withDensity (escapeSquareLogDensity A)
```

for the named base reference. It does not apply the result to the tagged posterior density,
identify a manuscript-scale marginal, align `A_n`, or prove conventional TV, Scheffé, or `L¹`
convergence.
