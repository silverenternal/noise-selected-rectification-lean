# R4 probability-measure certificates — 00→01 blueprint

## 00. Exact gap

`R4BranchAdaptedProbabilityDensityCertificates20260924.lean` proves that the
two literal normalized display-(14) functions are nonnegative, integrable,
and have Lebesgue integral one.  The signed-variation middleware already uses
the positive measures

`volume.withDensity (fun y => ENNReal.ofReal (p y))`,

but no theorem yet certifies these exact measures as probability measures.

## 01. Atomic target

First prove the reusable exact-reference implication

```lean
LebesgueProbabilityDensityCertificate p →
  IsProbabilityMeasure (r4DensityMeasure p).
```

Then instantiate it, without changing a map, normalizer, reference measure,
or index, for the literal raw and selected-contact normalized functions.  The
proof must convert the real integral to the `lintegral` appearing in
`withDensity` using the certificate's same integrability and nonnegativity
fields.

This atom closes the probability-measure part of the conventional-TV
preconditions.  It does not identify half variation with a supremum over
measurable events.
