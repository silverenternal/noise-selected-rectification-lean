# G1-2 refined source/window countable allocation evidence — 2026-09-21

## Registered source

`G1_2RefinedSourceWindowCountableAllocation20260921.lean` registers
`exists_enumerated_disjoint_refinedSourceWindow_cover_zeroFibre`.

## Kernel-checked statement

For an `NSRSFibreSkeleton`, clean-stratum compatibility and local stratum
ownership, assume a family
`commonWindow : zeroFibre → Set ambient` such that, at **every** literal
zero-fibre centre, `commonWindow x` is open and contains `x`.  If the literal
zero fibre is nonempty, Lean constructs:

- `centers : ℕ → zeroFibre`;
- the point-centred refined parent sets
  `U n = zeroFibreCanonicalSource (centers n) ∩ commonWindow (centers n)`;
- Borel least-index cells `disjointifyCover U n`;
- pairwise disjointness, and a cover of the literal zero fibre; and
- `disjointifyCover U n ⊆ U n` for every `n`.

The proof composes the existing Lindelöf subcover theorem with an enumeration
of its nonempty countable centre set and the established least-index
construction.  Thus it supplies the global countability/disjointification
interface that a later source-window local theorem can consume.

## Boundary

The open/common-window family is an explicit hypothesis.  Current NSR-S APIs
do **not** provide it from the fixed-source Euclidean coordinate window, do
not prove source containment in such a window, and do not derive any slice
image, tangent pullback, area identity, allocation-to-image theorem, or tail
estimate from this atom.  Disjointification can remove the selected centres
from their own cells, so no centre-based local conclusion is silently asserted
for a cell; only its recorded parent-set containment is used.

## Focused replay

```text
lake env lean Research/NoiseSelectedRectification/G1_2RefinedSourceWindowCountableAllocation20260921.lean
```

The focused replay prints only Lean's standard `propext`, `Classical.choice`,
and `Quot.sound` dependencies.
