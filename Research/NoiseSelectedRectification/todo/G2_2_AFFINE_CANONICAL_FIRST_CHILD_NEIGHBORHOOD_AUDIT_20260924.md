# Semantic audit: affine canonical first-child neighbourhood

Status: `passed_scoped`.

## Literal identities checked

- The canonical child is the existing
  `nearLevelCanonicalAllocatedStratumSlice ... 0`, via the existing
  `affineCanonicalChild` abbreviation.
- Its centre is the `nearLevelCanonicalAllocationBase ... 0` already exported
  from the exact source index used by the canonical allocation.
- `disjointifyCover U 0 = U 0` is used definitionally; no conclusion is drawn
  from countable union coverage.
- The affine `Unit` stratum is identified with the exact zero fibre.
- The anchored producer is re-run after prepending that exact base to its
  centre enumeration.  Its local windows, tangent cells, floor bounds, area
  formula, inverse windows, disjointness, and reassembly are derived again for
  this new enumeration rather than transported across unequal cells.

## Result

`exists_affineCommonWindowRetainedAllocation_firstCanonicalChild_local`
constructs a real retained affine allocation `R` such that its literal
anchored centre at label `0` is the exact base of literal canonical child `0`,
and that child is a relative neighbourhood of the same centre in the exact
zero fibre.

The downstream theorem
`exists_aligned_labelZero_firstCanonicalChild_areaCertificate` discharges the
previously caller-supplied local-incidence premise and produces the existing
same-cross-image area certificate for the literal pair `(0,0)`.

## Scope boundary

The canonical construction still requires the explicit
`HasCanonicalNearLevelNonescape` witness.  This file does not construct that
witness, prove a uniform reciprocal grid, provide a selector for every
anchored label, prove a global normal-tube estimate, or establish posterior
tails, NSR-S, novelty, priority, or submission readiness.

The earlier obstruction for arbitrary independently selected anchored
allocations remains valid.  The new theorem changes the producer by
front-loading one already canonical base; it does not infer equality of two
opaque choices.

