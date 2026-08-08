# Radial-Twist Full Fixed-Centre Selection

## Result

For the explicit nonlinear Gaussian radial-twist fibre, fix a strictly
interior core source point `x0`, positive OU refresh variance `c`, and the
contracted observation centre

```text
z_epsilon = G_(c,1-epsilon)(x0).
```

Under the quantitative core assumptions in the Lean theorem,

```text
posteriorVelocity(kappa,c,1-epsilon,z_epsilon)
  -> affineRadialTwist(kappa,x0) - sqrt(1-c) x0
```

as `epsilon -> 0+`.  The checked declaration is
`posteriorVelocity_tendsto_terminalBaseDrift_at_contractedCentre` in
`RadialTwistFullFixedCentreLimit.lean`.

## Why the proof is not a point-mass shortcut

The singular kernel height and the shrinking two-dimensional source area are
rescaled exactly.  On every fixed symmetric source window, dominated
convergence identifies the limiting response, and the odd linearized term
cancels.  A compactness argument supplies the required derivative bound from
the actual radial twist rather than assuming it.

The full core is then recovered by an epsilon--radius argument: first choose a
large fixed radius to suppress the Gaussian zero- and first-moment tails, and
only then let `epsilon` vanish.  This quantifier order is essential; the
fixed-window DCT theorem is never applied to a growing window.

Finally, the outside-core contribution is retained as the centred defect

```text
outsideNumerator - outsideMass * terminalBaseDrift.
```

It is never divided by its own vanishing mass.  A stable two-branch quotient
identity instead multiplies it by the inverse core mass, whose boundedness is
certified on an independent fixed inner box.

## Formal dependency chain

```text
exact local rescaling
  -> fixed-window DCT
  -> odd cancellation
  -> normalized fixed-window defect
  -> epsilon--radius core assembly
  -> outside centred-defect control
  -> full two-branch quotient limit
```

All exported declarations pass the trusted boundary with only Lean's standard
`propext`, `Classical.choice`, and `Quot.sound` foundations.  There is no
`sorry`, custom axiom, or opaque theorem shortcut.

## Claim boundary

This is a fixed-centre terminal-time theorem at fixed positive `c`.  It does
not yet prove convergence along a rectification characteristic, the
`c -> 0` generator, global polar-factor selection, or a Brenier convergence
theorem.  The next analytic gates are:

1. construction of the actual fixed-`c` characteristic and terminal tracking;
2. independently, the fixed-`t<1`, `c -> 0` multibranch posterior limit;
3. one common `L1`-in-time envelope for the advected posterior velocities;
4. the actual characteristic integral equation and its stable initial data;
5. only after those, differentiation of the rectification endpoint in `c`.

`TWO_PARAMETER_LIMIT_LEDGER.md` records why the first terminal limit cannot
replace the second refresh limit or justify exchanging them.

The theorem boundary and nearby prior theories are recorded in
`PRIOR_ART_BOUNDARY_FIXED_CENTRE_CHARACTERISTICS_2026-08-04.md`.
