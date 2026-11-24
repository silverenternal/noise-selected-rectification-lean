# G2 periodic Plane affine-conjugacy evidence (2026-09-14)

## Scope

This evidence concerns only the isolated roots of the periodic positive
witness.  It supplies the ambient affine/linear data needed before a
rank-selected local-inverse transport can be instantiated.  It does not
claim a uniform local-inverse radius, equality of local allocation cells, or
the global G2-2 physical-to-intrinsic bridge.

## Lean-checked atoms

`P2NSRSPeriodicIsolatedPlaneAffineConjugacy.lean` proves:

1. `periodicIsolatedPlaneSourceTranslation` is the actual Plane-valued affine
   translation taking the root-zero isolated point to root `n`.
2. `periodicIsolatedPlaneOutputSignLinear` is the Plane transport of the
   explicit pair-coordinate sign reflection, and
   `periodicIsolatedPlaneOutputSignEquiv` packages it as a continuous linear
   equivalence.
3. `periodicPlaneForward_sourceOutput_conjugacy` proves the global identity
   `F (T_n x) = S_n (F x)` in the Euclidean NSR-S ambient.
4. The output reflection is involutive both as a function and as the bundled
   linear map.
5. `fderiv_periodicPlaneForward_isolated_output_conjugacy` proves the actual
   derivative conjugacy at the selected roots.  It yields
   `periodicIsolatedPlaneOutputSignRangeEquiv`, a continuous-linear
   equivalence of the two frozen derivative-range subtypes.
6. `periodicIsolatedPlaneTangentKernelEquiv` packages the two actual
   rank-selected tangent kernels as equivalent zero submodules.
7. `periodicIsolatedRankSelectedWithLpEquiv` combines those two checked
   factors through the literal `WithLp.prodContinuousLinearEquiv` transports.
   It is therefore an actual type-correct candidate `Q` between the two
   dependent rank-selected coordinate targets.

The focused check passed:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSPeriodicIsolatedPlaneAffineConjugacy.lean
```

The printed axiom audit for the exported conjugacy uses only the allowed Lean
boundary (`propext`, `Classical.choice`, `Quot.sound`), with no `sorryAx`.

## Remaining dependent-coordinate obligation

The local-inverse transport theorem still requires a continuous-linear
equivalence between the two complete targets

```text
WithLp 2 (range (D F x_0) x kernel (D R_{x_0} x_0))
WithLp 2 (range (D F x_n) x kernel (D R_{x_n} x_n)).
```

The full dependent `Q` now exists as
`periodicIsolatedRankSelectedWithLpEquiv`.  The remaining step is to prove
that this particular `Q` conjugates the nonlinear frozen
projected-residual/tangent coordinates.  That equality is not a consequence
of derivative conjugacy alone: it must account for the root-dependent frozen
range projections.  Until it exists, local-inverse germ equivariance remains
unproved.
