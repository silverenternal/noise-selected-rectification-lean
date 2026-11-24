# R4 compact-separation envelope integrability blueprint

Date: 2026-09-24

For positive natural orders `m,n` and `α >= 0`, define the explicit,
`L`-independent three-piece function

```text
E(y) = 3^α 1_[-1,3](y)
     + |y|^α exp(-y^(2(m+n))/2) 1_(-∞,-1)(y)
     + |y|^α exp(-y^(2(m+n))/(2·3^(2n))) 1_(3,∞)(y).
```

The middle indicator is integrable because its interval has finite Lebesgue
measure.  Each positive power-exponential tail is integrable on `Ioi 0` by
the real-power exponential-tail lemma; restrict the right tail to `Ioi 3`.
Obtain the left-tail result by composing that same positive-ray result with
negation and then restrict it to `Iio (-1)`.

The target is exactly `Integrable E volume`.  This blueprint does not assert
that the R4 weighted kernel, its normalized ratio, or any other function is
bounded by `E`.
