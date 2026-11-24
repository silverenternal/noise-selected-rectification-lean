# R4 compact positive-separation normalizer floor blueprint

Date: 2026-09-24

For fixed positive natural contact orders and `0 <= L <= 2`, use the literal
kernel on the fixed interval `[0,1]`.  There, `y^(2m) <= 1` and
`(y-L)^(2n) <= 2^(2n)`, so the kernel has the parameter-independent floor

```text
exp (-(2^(2n))/2).
```

Integrate that constant over the literal restriction of Lebesgue measure to
`[0,1]`, then use restriction monotonicity to obtain the same floor for
`H m n L`.  This includes the fused endpoint `L = 0`.

The target is only a compact-cylinder denominator middleware.  It does not
bound a weighted numerator, form a normalized ratio, use reflection, or
prove display (13) or (14).
