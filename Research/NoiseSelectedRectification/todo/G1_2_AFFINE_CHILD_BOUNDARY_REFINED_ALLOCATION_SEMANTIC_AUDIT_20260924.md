# G1-2 affine child-boundary-refined allocation semantic audit (2026-09-24)

## Literal-object audit

- **Old centre:** retained as `A...center i`; the centre repeats across `k`.
- **Old tangent cell:** cut by the exact preimage of the literal canonical
  child, using the existing `affineJointCell` definition.
- **Slice map:** unchanged `actualZeroSlice` at the retained old centre.
- **Canonical child:** unchanged `affineCanonicalChild hnonescape hne k`.
- **New ambient cell:** exactly the already proved `affineJointImage (i,k)`.
- **Index conversion:** `Nat.unpair`/`Nat.pair`; no choice function or
  extensional relabelling is hidden.
- **Floor domain:** the old floor domain at `i` intersected with the same
  canonical child `k`.

## What is proved

The refined family is a genuine continuous floor-refined anchored allocation.
Every new actual slice image lies wholly in its recorded literal canonical
child.  The new images are Borel and globally pairwise disjoint and reassemble
the literal zero fibre.  Any fixed ambient measure therefore reassembles as an
exact one-time `tsum` over the new images.  Hence a single-child selector and
the old bridge interface exist for this refined family.

## What is not proved

- No selector is inferred for the original unrefined allocation.
- Canonical nonescape is not derived.
- No normal tube, density comparison, charge inequality, summability, tail,
  or posterior theorem is claimed.
- The repeated centres do not identify distinct tangent types abstractly;
  definitional equality follows only because decoded cells with the same old
  index use the same literal centre.
