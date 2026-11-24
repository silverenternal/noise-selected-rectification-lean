# G2-2 affine certified normal-tube charge closure — blueprint (2026-09-24)

## Human statement

Fix the real affine allocation `A`, its anchored centre `i`, a physical cell
`cell`, and the canonical child `k`.  Assume:

1. `cell` is a measurable local canonical COV cell at that exact centre;
2. its physical mass has the frozen-Haar coordinate integral representation;
3. the coordinate footprint is a cylinder over `normalWindow` and the literal
   `canonicalOwnedBaseFootprint`;
4. the coupled coordinate density has a measurable normal-times-base envelope;
5. the normal envelope integral is at most `normalConstant`;
6. the base weight is pointwise at most the retained coefficient `coeff i`;
7. the exact same `(A, cell, i, k)` has an
   `AffineSameCrossImageAreaCertificate`.

Then the physical cell mass is at most

`normalConstant * sliceCharge ... k`.

## Dependency edge and atomic proof

- `G2_2FrozenHaarCoupledNormalTube20260923` reduces physical mass to the
  product of the normal integral and a literal base-footprint integral.
- `G2_2AffineSameCrossImageAreaCertificate20260924` turns hypotheses 6–7 and
  the literal affine `G_q` floor into the exact same-child base charge bound.
- Substitute the second theorem into the first without changing `A`, `cell`,
  the anchored centre, `i`, or `k`.

The only small typing middleware is `affineAnchoredStratumCenter`, which
retypes the already retained zero-fibre centre as the unique affine stratum.

## Falsification and retirement conditions

- If the area certificate uses a different cell or different indices, the
  theorem must not elaborate.
- If the base weight has no pointwise `≤ coeff i` bound, the charge comparison
  does not follow.
- A raw/global COV, a selected RN calibration, or a normal envelope alone must
  not be substituted for the explicit frozen-Haar COV and cylinder premises.
- This node is retired if it merely reintroduces the whole base-charge
  inequality as a premise.  The implemented theorem does not do so.

## Scope

This closes one normal-tube middleware edge.  It does not produce the live
inverse-COV equality, cylinder, density envelope, normal integral estimate,
canonical nonescape, posterior normalization, tail limit, or general G2.

