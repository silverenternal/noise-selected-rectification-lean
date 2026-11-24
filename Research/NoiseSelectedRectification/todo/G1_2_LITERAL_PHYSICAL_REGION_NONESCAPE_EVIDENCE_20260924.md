# G1-2 literal physical-region nonescape evidence (2026-09-24)

Status: **focused Lean replay passed.**

## Checked artifact

`G1_2LiteralPhysicalRegionNonescape20260924.lean` proves a reusable
literal-region interface and then instantiates it on the affine unit tube.
The checked conclusions include:

- an exact forgetful adapter from canonical nonescape to the parameterized
  literal-region interface;
- open/Borel status of `affineExplicitPhysicalTube r`;
- containment of the literal affine zero fibre in the unit tube;
- nonescape at the explicit level `1 / sqrt 2`;
- generic and affine-specific pointwise Gaussian complement bounds;
- a genuine probability-prior set-integral complement bound; and
- super-polynomial decay of that same complement integral after every fixed
  finite normal rescaling.

## Replay

```sh
lake env lean \
  Research/NoiseSelectedRectification/G1_2LiteralPhysicalRegionNonescape20260924.lean
```

The focused replay passed on 2026-09-24.  Every printed declaration depends
only on the permitted standard axioms:

```text
propext
Classical.choice
Quot.sound
```

Source scan found no `sorry`, `sorryAx`, `axiom`, or `admit` declaration in
the new module.

## Claim boundary

This is a passed model-specific complement/tail atom plus generic middleware.
It is not evidence for selected-source transport, canonical nonescape,
canonical allocation or charge, general NSR-S, posterior convergence, PDE,
OU flow, priority, or submission readiness.
