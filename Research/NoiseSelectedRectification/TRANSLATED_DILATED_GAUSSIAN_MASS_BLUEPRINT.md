# Translated–Dilated Gaussian Mass Blueprint

## Chart choice

Use the fixed product box

```text
Xi(R) = {ξ : |ξ₁|≤R, |ξ₂|≤R}
```

and its translated dilation

```text
B(x₀,ε,R) = x₀ + ε Xi(R).
```

For `ε>0`, membership is proved in both directions, so this chart composes
directly with `coreBoundaryLayerPoint t x₀ ξ` after setting `ε=1-t`.

## Exact volume and density sandwich

The coordinate intervals have length `2εR`; hence for `ε,R≥0`,

```text
volume(B(x₀,ε,R)) = 4 R² ε².
```

If `radiusSquared x₀≤B₀` and `0<ε≤1`, every point of the box satisfies the
ε-independent radius bound

```text
radiusSquared x ≤ 2(B₀+2R²).
```

The normalized planar Gaussian density is therefore bounded between

```text
(2π)⁻¹ exp(-(B₀+2R²))    and    (2π)⁻¹.
```

Multiplying by the exact volume yields explicit strictly positive constants
`C_lower(B₀,R)` and `C_upper(R)` such that

```text
C_lower ε² ≤ γ₂(B(x₀,ε,R)) ≤ C_upper ε².
```

## Boundary

The theorem is a source-mass result. Applying it inside the radial core still
requires the separately formalized interior-margin condition for `x₀`. It does
not by itself prove a posterior denominator asymptotic, normalized numerator
cancellation, endpoint-uniform quotient, or generator theorem.
