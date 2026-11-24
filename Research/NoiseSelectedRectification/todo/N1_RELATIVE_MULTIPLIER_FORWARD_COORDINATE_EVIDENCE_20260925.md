# N1 relative multiplier: forward-coordinate reduction (2026-09-25)

Scope: second-stage N1/G2 only.

## Kernel-checked result

`N1GenericStrengthenedCoordinateInjectivity20260925.lean` proves, on the
derivative-strengthened closed-grid ball:

1. the glued Cramer scale is at most one;
2. the derivative of the complete Euclidean rank-selected product coordinate
   is injective, not merely its frozen normal block;
3. its norm determinant is therefore strictly positive;
4. mutually inverse differentials have reciprocal norm determinants; and
5. after the fixed product Haar normalization, the literal
   `actualRawMultiplier` is exactly

   ```text
   (live forward product-coordinate Gram)⁻¹
     * (prior normalizing constant * Gaussian weight at the inverse image).
   ```
6. the Gaussian ratio is isolated exactly, and if the same-tangent
   zero-normal point `z⁰` lies in `closedBall x r`, then

   ```text
   gaussianWeight(z)
     ≤ exp((‖x‖ + r)^2 / 2) * gaussianWeight(z⁰).
   ```

   This bound is uniform in the off-zero point `z`; its energy has the
   favourable sign.
7. the complete live product-coordinate derivative has the explicit lower
   singular scale

   ```text
   (sigma(x) / 4) * ‖v‖ ≤ ‖D(Psi_x)(z) v‖;
   ```

8. it has the centre-uniform upper scale

   ```text
   ‖D(Psi_x)(z) v‖
     ≤ (‖Df(x)‖ + sigma(x)/2 + 1) * ‖v‖;
   ```

9. consequently, for any `z,z⁰` in the same strengthened ball,

   ```text
   J(z⁰) ≤
     ((‖Df(x)‖ + sigma(x)/2 + 1) / (sigma(x)/4))^d * J(z).
   ```

   This is uniform in both points and has no compact supremum.

Focused verification:

```text
lake env lean \
  Research/NoiseSelectedRectification/N1GenericStrengthenedCoordinateInjectivity20260925.lean
```

passes.  All printed declarations use only `propext`, `Classical.choice`, and
`Quot.sound`; no `sorryAx` occurs.

## Closed determinant atom

For an off-zero coordinate `p` and its same-tangent zero-normal coordinate
`p⁰`, write `z = Xi(p)`, `z⁰ = Xi(p⁰)`, and

```text
J(z) = normalGramFactor (D(Psi_x)(z)).
```

The requested forward determinant quantity is now proved with the explicit
constant

```text
A = ((‖Df(x)‖ + sigma(x)/2 + 1) / (sigma(x)/4))^d.
```

Together with the proved ball-energy factor, it yields
`H(p) ≤ A * exp((‖x‖+r)^2/2) * H(p⁰)`.  No tangent Jacobian or auxiliary
compact supremum remains in this reduction.

## Relative multiplier caller

`N1GenericRelativeNormalMultiplierClosure20260925.lean` defines the literal
rectangle predicate `HasStrengthenedInverseRectangleGeometry`.  It requires
the existing target validity, inverse germ and `C¹` facts, together with the
single geometric statement that each actual inverse image lies in the same
strengthened ambient ball.

The theorem

```text
hasActualRelativeNormalMultiplierBound_of_strengthenedGeometry
```

then proves the existing `HasActualRelativeNormalMultiplierBound` gate with
the explicit constant

```text
((M / (sigma/4))^d) * exp((‖x‖ + rho)^2/2),
M   = ‖Df(x)‖ + sigma/2 + 1,
rho = closedGridDerivativeStrengthenedUsableRadius(data,hC2,x).
```

Its focused Lean check passes with only `propext`, `Classical.choice`, and
`Quot.sound`.  Thus the analytic relative-multiplier comparison is closed
conditionally on literal strengthened-ball containment.  Constructing a raw
rectangle with that containment is the remaining geometric selection step.

That selection is now also instantiated.  The same module proves
`exists_strengthenedInverseRectangleGeometry_weightedLimit`, refining the
weighted actual rectangle simultaneously inside the inverse-continuity ball
and the open inverse-germ agreement neighbourhood.  Hence one literal radius
retains:

- target validity, inverse germ equality and `C¹` regularity;
- strengthened ambient-ball containment;
- the weighted finite-noise limit; and
- the explicit relative multiplier bound.

Finally,
`haar_mul_norm_rescaledIntegrand_le_principalCharge_of_strengthenedGeometry`
combines this relative bound with the strengthened-radius Gram caller.  For
every retained tangent point it bounds the literal finite-noise rescaled
integrand by the standard normal Gaussian times the registered zero-slice
principal-charge density, with the explicit centre constants above.  Its
focused check also uses no `sorryAx`.
