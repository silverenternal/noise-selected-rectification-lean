# R2 joint-witness slab/sublevel evidence

Source: `R2MovingProductSlabJointSublevel.lean`.

The new atom obtains one radius by the literal minimum of the local
COV/likelihood radius and the local residual-control radius.  With
`s = r / 2`, the *same* nonlinear image

```text
Xi (WithLp.toLp (closedBall p0.fst epsilon x closedBall p0.snd s))
```

has both of the following properties for `0 < epsilon <= s`:

1. its actual compatible-prior Gaussian likelihood mass is at least
   `c * epsilon ^ normalRank x`;
2. it is contained in the literal residual sublevel of radius
   `Lres * epsilon`.

`exists_joint_sublevelMass_ge_noise_pow` then uses likelihood `<= 1` on
that identical image to prove the local prior/sublevel-mass lower bound.
The theorem is a single-clean-stratum-point result.  It supplies neither a
global sublevel cover nor an upper power law, and therefore makes no NSR-S
or posterior-selection assertion.

Verification performed from repository root:

```text
lake env lean Research/NoiseSelectedRectification/R2MovingProductSlabJointSublevel.lean
```

The two `#print axioms` lines report only `propext`, `Classical.choice`, and
`Quot.sound`; no `sorryAx` or custom axiom is introduced by this file.
