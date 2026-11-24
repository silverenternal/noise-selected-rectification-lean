# N1 selected-subset coordinate identity semantic audit (2026-09-24)

## Object matching

- The physical parent is exactly `P.cell`.
- The map is exactly `affineAlignedPhysicalToSelectedProduct P`, already
  defined as the raw rank-selected chart at
  `P.R.A.allocation.anchored.center 0`.
- The parent target is exactly `affineAlignedSelectedProductCell P`, whose
  definition is the canonical coordinate representative at the same centre.
- The subcell uses the literal preimage of the caller's selected set `S`.

No explicit global affine chart, translated-raw pair cell, or alternative
centre is introduced.

## Identity audit

After rewriting both canonical coordinate cells with
`canonicalOwnedCoordinateSubcell_eq_rankSelectedChart_image`, the theorem is
the elementary exact identity

`f '' (C ∩ f ⁻¹' S) = f '' C ∩ S`.

The proof constructs the witnesses in both directions.  It requires no
injectivity, almost-everywhere replacement, or null-boundary argument.

## Consequence and boundary

This closes the product-set identity listed as item 4 in the live subset-COV
audit.  Measurability and every pointwise source/window condition inherit to
the subcell.  Derivative-coordinate integrability inheritance remains a
separate analytic middleware atom, so the live measure COV is not yet marked
unconditional.

## Verification status

The first root focused replay found one proof-engineering failure in the final
identity: rewriting both canonical-image theorems sequentially triggered a
structure-transparency mismatch for `hclean`.  The repaired proof stores both
typed equalities before any unfolding and composes them through an explicit
image/intersection lemma.  This is a proof-shape repair only; all literal
objects and the statement are unchanged.  Root focused replay of the repaired
proof passed with only `propext`, `Classical.choice`, and `Quot.sound`.
Registration and full replay remain pending.
