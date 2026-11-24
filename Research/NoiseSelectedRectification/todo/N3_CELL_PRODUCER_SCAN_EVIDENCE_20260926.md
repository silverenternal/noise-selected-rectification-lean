# N3 cell-producer scan (2026-09-26)

The active N3 producer modules were replayed against the remaining
`N3_FIXED_CELL_PHYSICAL_CALLER` interface.

## Available producers

- `N2NearLevelCanonicalSubcellCOVAssembly20260926` gives measurable ambient
  chart images and square COV identities for canonical allocated subcells.
- `N2NearLevelCanonicalStratumSlicePhysicalBase20260926` identifies the
  promoted labelled zero-fibre physical base and gives its ambient COV identity.
- `P2N3NormalCoordinateRatioMiddleware20260926` and
  `P2N3FixedCellRatioComposition20260926` give ratio limits once normal-profile
  limits, image identification, and remainder bounds are supplied.
- `P2N3PromotedRegionGapBridge20260926` gives the Gaussian gap only for the
  complement of the whole promoted region.

## Missing dependency

None of these producers identifies the Hausdorff image of an arbitrary
allocated cell, proves the fixed-cell normal-coordinate rescaled profile, or
shows that the complement of one cell lies in the promoted gap.  The existing
finite noninjective disjointification countermodel rules out inferring the
first item from source disjointness alone; the whole-region gap theorem does
not imply the per-cell gap.

## Disposition

No new unconditional N3 cell theorem is valid from the current imports.  The
interface remains `blocked`; the conditional ratio and BL middleware stays
registered and reusable once the missing physical certificates are supplied.
