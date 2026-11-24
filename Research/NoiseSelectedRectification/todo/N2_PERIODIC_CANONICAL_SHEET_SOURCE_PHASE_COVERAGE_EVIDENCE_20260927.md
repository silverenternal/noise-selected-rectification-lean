# Conditional canonical sheet phase-band coverage bridge (2026-09-27)

`N2PeriodicCanonicalSheetSourcePhaseCoverage20260927.lean` adds two
conditional, literal-allocation results.

* `global_sheet_strip_of_fundamental_strip_and_two_shift_back` globalizes a
  positive sheet-source strip known on the compact horizontal interval
  `[0,2]`, assuming only the explicit pullback premise
  `HasSheetSourceTwoShiftBack` for the *actual* canonical sheet-source union.
  The proof shifts `(s,y)` by an integer two-shift into `[0,2]`, applies the
  fundamental strip, and pulls the membership back.
* `canonical_nonescape_of_sheet_phase_transport_and_root_bound` combines the
  resulting global sheet strip with a uniform lower bound on the literal
  isolated-root least-grid radii through the existing exact two-branch
  criterion.  It therefore yields `HasCanonicalNearLevelNonescape` only under
  both explicit source premises.

The theorem does not identify independently selected `Classical.choose`
sources under translation and does not infer `HasSheetSourceTwoShiftBack`
from periodicity of the forward map.  It is a conditional bridge for the
open N2 phase-band/source-transport interface; replacement atlases are not
used.

Focused check:

```text
lake env lean Research/NoiseSelectedRectification/N2PeriodicCanonicalSheetSourcePhaseCoverage20260927.lean
```

passes.  The theorem axiom print contains only `propext`,
`Classical.choice`, and `Quot.sound`.
