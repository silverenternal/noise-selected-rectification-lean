# R7 physical escape probability certificates — 00→01 blueprint

## 00. Exact gap

`R7PhysicalEscapeL1Interface20260924.lean` compares the two real functions

```lean
fun z => (escapeInverseDensity A (taggedNormalMarginal (D L beta)) z).toReal
fun z => (escapeInverseDensity A (taggedNormalMarginal (Q L beta T n)) z).toReal
```

against the one literal moving reference

```lean
escapePositiveReference.withDensity (escapeSquareLogDensity A).
```

The interface proves their half-`L¹` comparison but did not certify either
function as a probability density or either induced positive measure as a
probability measure.

## 01. Atomic target

For `A > 0` and the exact positive selected-head premise already consumed by
the L1 interface:

1. use the existing escape representation equalities to identify the two
   ENNReal `withDensity` measures with measurable pushforwards of the full
   physical posterior and selected physical candidate;
2. inherit `IsProbabilityMeasure` through those exact pushforwards;
3. prove a generic bridge from a measurable ENNReal probability density to
   an integrable, nonnegative, unit-integral `toReal` density;
4. certify the two exact real functions above and their exact
   `ENNReal.ofReal` `withDensity` measures.

No reference, density representative, parameter, normalizer, or index may be
changed.  Event-supremum TV remains outside this atom.
