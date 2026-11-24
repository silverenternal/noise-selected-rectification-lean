# R4 branch-adapted Hölder selected-contact error semantic audit

Date: 2026-09-24

`R4BranchAdaptedHolderSelectedContactError20260924.lean` exports only
`abs_sub_nearestContactWeight_le_holder_error`.  Under exactly a global
Hölder inequality for `ρ`, `0 <= δ`, and `0 <= α`, it proves

```text
|ρ (δ*y) - nearestContactWeight ρ δ l y|
  <= A * δ^α * twoContactDistance l y^α.
```

Here `nearestContactWeight ρ δ l y` is definitionally
`ρ (δ * nearestContact l y)`, and `twoContactDistance` is the literal
minimum of the distances to the two scaled contacts.  The proof uses the
registered physical selected-contact identity, so it does not replace the
selected contact by an unrelated branch or silently change coordinates.

No sign condition on `A` is added.  The `0 <= α` argument is retained to
match the manuscript Hölder range, though this isolated algebraic rewrite
does not otherwise consume it; the stated global Hölder premise supplies the
numerical inequality.  The result has no measurability, integrability, kernel, normalizer, quotient,
probability, total-variation, asymptotic, or display-(14) consequence.
