# R7 full escape / scalar q interface — evidence

`R7FullEscapeQLInterface20260924.lean` registers two exact pointwise theorems.

`fullEscapeReferenceDensity_critical_eq_half_sourceQL` proves that, for
`A>0`, `r>0`, positive equation-(49) normalizer, and `g(A)=2L`, the actual
full-posterior escape density on either Boolean branch equals the ENNReal lift
of the transcribed scalar equation-(17) density divided by two.

`fullEscapeReferenceDensity_critical_eq_half_sourceQL_of_scalar_root` derives
the cutoff premise from a supplied nonnegative scalar root and the named
scale `A=log(1+T)`.  It does not produce either input.

The focused check is:

```sh
lake env lean Research/NoiseSelectedRectification/R7FullEscapeQLInterface20260924.lean
```

The theorem axioms are only `propext`, `Classical.choice`, and `Quot.sound`.
The result is a source-formula and reference-normalization interface only;
it makes no convergence, TV, Scheffé, or root-selection claim.
