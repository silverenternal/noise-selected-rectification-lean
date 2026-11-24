# G2-2 affine C1 compact-sandwich same-cross-image semantic audit — 2026-09-24

## Literal-object audit

The theorem constructs `Q'` once through
`exists_halfRadius_compactSandwich`. Every subsequent producer consumes that
same witness:

- determinant bound: `Q'` and its sandwich `S`;
- physical and coordinate integrability: `Q'` and `S`;
- inverse-COV window and cylinder: `Q'.P`;
- envelope and normal integral: `Q'.P`, the same prior, and the same `H`;
- base coefficient: `Q'.P.R.c 0`;
- source image: `affineJointImage Q'.P.R.A hnonescape
  affineSheet_zeroFibre_nonempty (0,0)`.

The proof calls the sharper same-cross-image consumer directly. It never
passes through the older `sliceCharge 0` conclusion.

## Exact remaining global obstruction

The theorem still exports one label-zero cell. Global one-time reassembly
requires an indexed construction providing, for every active `(i,k)`:

1. a cell and same-index area certificate;
2. pairwise disjointness of the physical cells;
3. one finite normal constant valid uniformly across the family;
4. coverage of the intended ambient near-level region.

The theorem proves none of these family fields and therefore does not turn
the `(0,0)` square into a global cover.
