# Common normal Taylor modulus: actual profile sheet kernel

Date: 2026-09-27. Status: focused Lean theorem closed; N3 remains
`in_progress`.

`N3ProfileUniformNormalTaylorRemainder20260927.lean` proves a pointwise
bound, its integrated form, and an auxiliary moment bound for the actual
periodic-profile rescaled sheet. If an ambient observable
family has one shared quadratic normal Taylor bound

\[
 |f(s,h)-f(s,0)-h\,d_f(s)|\le K h^2,
\]

then its normal difference quotient, after subtracting the derivative trace
and multiplying by the true limiting sheet kernel, is bounded pointwise by
`K ε sheetQuotientMajorant`. The second theorem integrates this bound:

\[
 \left|\int \mathrm{sheetLimit}_g(s,u)
 \left(\frac{f(s,\varepsilon u)-f(s,0)}{\varepsilon}
       -u d_f(s)\right)\,ds\,du\right|
 \le K\varepsilon\int \mathrm{sheetQuotientMajorant}(s,u)\,ds\,du.
\]

The majorant is the already proved integrable common Gaussian polynomial
envelope. The same module also proves integrability of
`sheetQuotientMomentMajorant = |u| sheetQuotientMajorant`, the extra moment
needed to control the moving-kernel term for uniformly normal-Lipschitz
tests. The estimate is test-independent when `K` is common. It is a
quantitative normal-trace atom, **not** a uniform first derivative of the
whole posterior: the moving sheet-kernel term, root cells, cemetery, and
normalization still need composition. The theorem assumes the quadratic
normal Taylor bound; it does not infer it from unit bounded-Lipschitz alone.

Focused command:

```text
lake env lean Research/NoiseSelectedRectification/N3ProfileUniformNormalTaylorRemainder20260927.lean
```

Exit code 0. Both printed theorems depend only on `propext`,
`Classical.choice`, and `Quot.sound`.
