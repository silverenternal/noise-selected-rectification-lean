# N1 affine literal one-time ambient reassembly semantic audit — 2026-09-24

## Result

`N1AffineLiteralOneTimeAmbientReassembly20260924.lean` supplies the missing
countable-additivity middleware for a literal one-use charge.  It sums a
pairwise-disjoint physical family over `ℕ × ℕ`, preserves the exact
`affineJointImage A hnonescape hne p` at every index, and invokes the existing
global intrinsic-measure bound only after summing those nonrepeated pieces.

`G2_2AffineAlignedGaussianSameCrossImage20260924.lean` retains precisely that
sharper interface for the current aligned cell. Its left side is the same
`P.cell` and live physical weight as the physical inverse-COV theorem. Its
right side uses `P.R.c 0`, the exact `P.R.A`, the input `hnonescape`, the
literal affine zero-fibre witness, pair `(0,0)`, and `P.areaCertificate`.

## Why this avoids the multiplicity obstruction

The obstruction in `N1CrossIndexedMultiplicityObstruction20260924` applies
to a bound of the form `local(i,k) ≤ C * sliceCharge k`: fixing one `k` and
varying `i` repeats the same right-hand charge indefinitely.  The new theorem
instead assumes

```text
local(i,k) ≤ C * c i * H¹(affineJointImage(i,k)).
```

The cross-images are globally disjoint and reassemble the zero fibre once,
so the common intrinsic measure charges every image only once. No owner
multiplicity estimate is needed for this stronger interface.

## Exact remaining typed interface

The aligned same-cross-image theorem closes the local handoff only at
`(0,0)`. The registered compact-sandwich theorem still does **not** instantiate
the global producer. Its witness has:

- one square `Q'.P.cell`, not a family `cell (i,k)`;
- anchored index `i = 0` and canonical child `k = 0` fixed in its structure;
- a registered final conclusion with `sliceCharge ... 0`; the new unregistered
  local middleware retains the sharper `(0,0)` term before that weakening;
- no pairwise-disjoint family of shrunk C¹ squares;
- no equality or containment showing their union covers the literal
  canonical allocated cells or the residual near-level region;
- a normal constant produced from one compact determinant bound, with no
  uniform bound over all cross-indices.

The minimal next producer must therefore construct, for every active
`p = (i,k)`, a cell with the same `A`, centre `A...center i`, child `k`, and
an `AffineSameCrossImageAreaCertificate ... cell i k`; retain the sharper
base estimate

```text
∫⁻ baseFootprint baseWeight ≤ c i * H¹(affineJointImage ... (i,k));
```

through the normal-tube calculation; prove pairwise disjointness of those
physical cells; and obtain one finite normal constant valid for the family.
Coverage of the intended ambient near-level set is a separate typed field.

## Prohibited inference

The label-zero square cannot be renamed as a global allocation cell, and its
single `sliceCharge 0` estimate cannot be summed over anchored indices. The
new theorem proves neither such statement.
