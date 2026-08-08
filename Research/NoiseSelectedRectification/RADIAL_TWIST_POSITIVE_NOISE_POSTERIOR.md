# Positive-Noise Radial-Twist Posterior Measure Layer

`RadialTwistPositiveNoisePosterior.lean` connects the actual positive-noise
observation model to the concrete planar Mehler kernels.

For `0<c<1`, `0≤t<1`, and posterior variance

```text
v = (1-t)² c,
```

the correlation `a=sqrt(1-v)` lies in `(0,1)` and satisfies `1-a²=v`. For an
arbitrary deterministic centre `m`, the additive Lebesgue Gaussian kernel is
exactly

```text
K_v(m,z) = pLeb_a(a⁻¹m,z)
         = pGauss_a(a⁻¹m,z) ρ₂(z).
```

This records both reference-measure conventions and prevents the Gaussian
density from being omitted or counted twice.

## Denominator decomposition

The source Gaussian is split on the original measurable radial core before
applying the positive-noise contracted centre map `G_(c,t)`. Therefore

```text
D(z) = Dcore(z) + Doutside(z)
```

holds exactly, without assuming target-side support disjointness or importing
the zero-noise core inverse. The module proves `Dcore≤D`, `Doutside≤D`, and at
every fixed `c>0`, `t<1`:

```text
0 < D(z) < ∞.
```

Finiteness follows from the honest global kernel bound
`K_v≤[2πv]⁻¹` and preservation of the probability mass under the measurable
contracted map; it does not depend on a hidden kernel-normalization theorem.

## Formal boundary

This layer does not prove that the Gaussian kernel integrates to one, because
that fact is unnecessary for the stated positivity and finiteness results.
`RadialTwistPositiveNoiseNumerator.lean` now supplies fixed-parameter
numerator integrability and the exact core/outside split. Derivative exchange,
localized `1-t` cancellation, endpoint-uniform denominator bounds, and a
uniformly controlled posterior quotient remain separate analytic gates.
