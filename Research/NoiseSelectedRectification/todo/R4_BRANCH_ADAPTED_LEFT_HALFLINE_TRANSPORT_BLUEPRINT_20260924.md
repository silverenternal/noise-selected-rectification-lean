# R4 branch-adapted left-halfline transport blueprint

Date: 2026-09-24

For `s > 0`, set `y = s⁻¹ u`.  The exact source-halfline image and Jacobian
are

```text
y ≤ a  iff  u ≤ s a,
dy = s⁻¹ du.
```

Accordingly, for any real-valued integrand `f`, the required Haar/Lebesgue
identity is

```text
∫_{y≤a} f(y) dy = s⁻¹ ∫_{u≤sa} f(s⁻¹u) du.
```

The R4 left-contact scale is

```text
s(L,m,n) = L^(n/m),
s(L,m,n)^(2m) = L^(2n)  (L>0, m>0).
```

It is the scale that cancels the frozen remote factor `L^(2n)` in the
left-halfline majorant.  The next unproved step is an inequality obtained by
instantiating this identity with the actual contact-moment majorant and
simplifying its exponent.  That step still needs the resulting profile's
integrability and is not display (13).
