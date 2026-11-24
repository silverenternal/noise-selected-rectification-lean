# N1 affine coupled cross-covariance blueprint (2026-09-24)

## Objective

Derive the exact mixed second moment and covariance of the literal coordinates
of the second-stage normalized coupled law:

```text
E[a*t] = -1/2,
Cov(a,t) = -1/2.
```

All first and second moments and the product must be proved integrable before
the expectation algebra is used.

## Producer

Use the checked joint pushforward

```text
(a,t) ↦ (x,t) := (a+t,t),
(x,t) ~ N(0,1/2) ⊗ N(0,1/2).
```

The inverse scalar relation is `a=x-t`. Independence is supplied by the exact
product measure, not inferred from marginal laws.

## Atomic proof chain

1. Use `memLp_id_gaussianReal'` at exponent two for each Gaussian factor.
2. Lift these `MemLp` facts to the two product projections.
3. Form `x-t` in `L²`; pull `x-t` and `t` back through the checked shear by
   `memLp_map_measure_iff`. This proves `a,t ∈ L²` under the coupled law.
4. Obtain integrability of `a`, `t`, and `a*t` from those `L²` facts.
5. On the product law, compute

   ```text
   Cov(x-t,t) = Cov(x,t) - Var(t) = 0 - 1/2.
   ```

   Here `Cov(x,t)=0` comes from the product-measure covariance theorem and
   `Var(t)=1/2` from the Gaussian variance theorem.
6. Transport covariance through the exact shear map.
7. Prove the means of `x`, `t`, `x-t`, hence of `a,t`, are zero by Bochner
   `integral_map` plus the Gaussian mean theorem.
8. Apply `covariance_eq_sub` with the established `MemLp` witnesses to identify
   covariance with the mixed moment.

## Failure gate

No theorem is accepted if product integrability is omitted, if covariance is
computed only formally, or if independence is inferred from the two marginal
results. The law is the explicit normalized coordinate law only; no live
posterior is identified.
