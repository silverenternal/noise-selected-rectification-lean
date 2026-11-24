# R4 weighted-halfline reassembly semantic audit

Date: 2026-09-24

`R4WeightedHalflineReassembly20260924.lean` provides an exact partition
middleware.  Its R4 theorem is
`integral_nearestContact_rpow_mul_h_eq_Iic_add_Ioi`:

```text
Integrable (fun y => twoContactDistance L y ^ α * h m n L y) volume
→ ∫ y, f y = ∫ y in Iic (L / 2), f y + ∫ y in Ioi (L / 2), f y.
```

The weighted-kernel integrability certificate is an explicit hypothesis.
Accordingly, the theorem is available only after a caller has established
that exact global `f` is integrable in its own parameter range; it does not
derive weighted integrability from the unweighted `integrable_h` theorem.

The carrier proof establishes `Iic a ∪ Ioi a = univ` and
`Disjoint (Iic a) (Ioi a)`.  Thus the midpoint lies only in `Iic (L / 2)` and
there is no singleton correction or double counting.

The registered right transport has source carrier `Ici (L / 2)`.  It does
not provide an exact equality for the strict carrier `Ioi (L / 2)` used here:
their endpoint conventions differ.  A later consumer may only pass from the
strict right restriction to the closed-right estimate through nonnegative
restriction monotonicity after separately proving the needed nonnegativity;
it must not rewrite the two integrals as equal.

This middleware contains no profile bound, display-(13) statement, global
weighted-integrability proof, normalizer comparison, or probability claim.
