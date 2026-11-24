# G2 periodic local-inverse transport: verified frontier

## Delivered atom

`P2NSRSPeriodicIsolatedGermTransport.lean` proves that the isolated germ at
root `n` is obtained from the root-zero translation coordinates by

```
T_n(x,y) = (n + x, y),
S_n(a,b) = ((-1)^n a, b),
F(T_n(1 + u, 1 + v)) = S_n(F(1 + u, 1 + v)).
```

It also proves exact preservation of the squared Euclidean residual energy.
This is a global identity and does not use a local chart choice.

## Current formal blocker

The Euclidean rank-selected local inverse at a root `x` has domain

```
WithLp 2 ((fderiv R F x).range x
  (fderiv R (derivativeRangeResidual F x) x).ker)
```

so the domains at root zero and root `n` are distinct dependent types.  The
available strict-inverse API proves uniqueness only after a candidate inverse
is supplied with the *same* domain and a local-left-inverse statement:

```
HasStrictFDerivAt.localInverse_unique
  (hg : forall^e z in nhds x, g (coordinate z) = z)
```

The explicit `T_n/S_n` identity supplies neither the required continuous
linear equivalence between these selected range/kernel subtype products nor a
theorem that `derivativeRangeResidual` commutes with that equivalence.  In
particular, using the output reflection changes the frozen derivative range,
and Lean cannot identify its subtype with the root-zero range by definitional
reduction.

## Minimal reusable interface

The next theorem should be stated generally, before specializing periodic
data:

```
rankSelectedLocalInverse_congr_of_affineConjugacy
  (T : E equivL[R] E) (S : F equivL[R] F)
  (hF : forall z, f (T z) = S (f0 z))
  : exists Q,
      Q : euclideanCoordinate f0 x0 equivL[R]
            euclideanCoordinate f (T x0) /\
      forall^e q in nhds (coordinate f0 x0 x0),
        T (Xi0 q) = XiN (Q q)
```

Its proof must construct `Q` from the derivative-range and kernel transports,
then invoke `localInverse_unique`.  Only after that theorem exists can the
periodic root-zero radius be transported into one uniform F-local inverse
radius.  The present atom narrows the remaining work to this dependent-type
transport; it does not assert uniformity.
