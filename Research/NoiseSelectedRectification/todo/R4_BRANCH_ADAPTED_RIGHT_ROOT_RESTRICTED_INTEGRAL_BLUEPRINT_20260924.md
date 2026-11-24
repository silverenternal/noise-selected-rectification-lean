# R4 right-root restricted-integral blueprint

Date: 2026-09-24

For `0 < m`, `0 < n`, and `L ≥ 2`, let `r_R = L^(-m/n)` and let the
right-root window be `W_R = Icc (L-r_R) (L+r_R)`.  The preceding right-root
neighbourhood atom gives the literal pointwise floor

```text
exp (-(3/2)^(2m)/2) ≤ h m n L y   (y ∈ W_R).
```

The constant has an exact restricted integral:

```text
∫ y, c ∂(volume.restrict W_R) = c * (2 * r_R).
```

The window is measurable and finite, so the constant is integrable on its
restriction.  `integrable_h hm hn L` restricts to the same measure.  Applying
integral monotonicity to the pointwise floor yields

```text
exp (-(3/2)^(2m)/2) * (2 * r_R)
  ≤ ∫ y, h m n L y ∂(volume.restrict W_R).
```

This is a right-root-only restricted-integral result.  It neither imports the
left-root restricted-integral atom nor combines the two windows, estimates the
whole-line integral, proves display (13), or states a probability conclusion.
