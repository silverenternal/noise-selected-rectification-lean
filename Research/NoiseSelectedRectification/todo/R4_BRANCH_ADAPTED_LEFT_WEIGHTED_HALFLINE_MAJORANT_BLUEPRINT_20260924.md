# R4 display-(13) left weighted-halfline majorant blueprint

Date: 2026-09-24

Put `d_L(y)=min(|y|,|y-L|)` and `s=L^(n/m)`.  The atom records only the
following pointwise statements.

For arbitrary `m,n : Nat`, `α,L,y : Real`, `L>0`, and `y≤L/2`,

```text
d_L(y)^α h(m,n,L;y)
≤ |y|^α exp(-(y^(2m)(L/2)^(2n))/2).
```

For arbitrary `n : Nat`, `α,L,u : Real`, `m : Nat`, `L>0`, `m>0`, and
`u≤s(L/2)`, the exact scale cancellation gives

```text
s^α d_L(s⁻¹u)^α h(m,n,L;s⁻¹u)
≤ |u|^α exp(-u^(2m)/(2*2^(2n))).
```

No sign or interval condition on the real exponent `α` is needed for these
Lean pointwise statements: absolute values and the positive scale make every
real power factor nonnegative.  The manuscript range `0<α≤1`, `0<m`,
`0<n`, and `L≥2` is a stricter specialization.

The atom contains no integral, integrability, Jacobian, full moment,
normalizer, quotient, display-(13), or display-(14) assertion.
