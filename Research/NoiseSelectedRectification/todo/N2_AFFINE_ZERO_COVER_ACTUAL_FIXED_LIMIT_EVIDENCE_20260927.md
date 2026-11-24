# Explicit affine zero-cover: actual fixed-cell limits and coefficient conservation (2026-09-27)

**State: passed for the explicit zero-cover allocation; scoped, not a canonical-selector theorem.**

`N2AffineZeroCoverCoefficient20260927.lean` defines the literal affine
zero-cover cells obtained from the explicit ball-parent/disjointification
allocation.  For every index `n`,

```text
tendsto_zeroCover_actualCell_likelihood_div_epsilon n
```

proves that the genuine Gaussian-prior likelihood of the actual ambient cell,
divided by `epsilon`, tends to its own normalized tangent Gaussian coefficient
`zeroCoverCoefficient n`.  The proof uses the literal affine physical
coordinate, the exact normal rescaling, and the a.e. normal-indicator trace
proved for the same disjointified ball cell; it does not replace the physical
cell by a proxy.

The same file proves

```text
hasSum_zeroCoverCoefficient_one
```

from pairwise disjointness and coverage of the full zero line.  Hence this
explicit allocation has a genuine countable coefficient conservation law and
cellwise fixed-noise limits.

Scope boundary: the zero-cover allocation is an explicit certified affine
model.  It is not identified with the opaque original canonical
`Classical.choose` allocation, and it does not discharge the canonical
`HasCanonicalNearLevelNonescape` premise or the generic nonlinear N2 physical
majorant.  It therefore contributes a reusable conditional/certified branch,
not an unconditional NSR-S theorem.

Verification:

- `lake build` succeeds with the source registered in the project tree;
- the relevant declarations report only `propext`, `Classical.choice`, and
  `Quot.sound` in their axiom footprint;
- the source introduces no `sorry`, custom axiom, or opaque trust escape.

