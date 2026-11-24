# R7 raw square origin CoV evidence

**Date:** 2026-09-24  
**Status:** `passed` — raw positive and negative origin-touching square branches.

`R7RawSquareOriginCOV20260924.lean` constructs and kernel-checks:

- `map_square_source_Ioc_eq_target_Ioc`;
- `map_square_sourceNeg_Ioc_eq_target_Ioc`;
- their positive and negative compositions with `escapeScalar A` on the literal windows
  `Ioc 0 (unescapeScalar A c)`, for `A > 0`, `c > 0`.

The proof applies `lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn` to `sqrt`, and the
antitone counterpart to `-sqrt`, on each Borel test set intersected with `Ioc 0 b`. Exact image
lemmas identify these images with the actual `source` and `sourceNeg` restrictions. Therefore no
finite-mass hypothesis, `Icc a b` truncation, conditional consumer, or limiting interchange is
used to cross the origin.

Focused verification:

```sh
lake env lean Research/NoiseSelectedRectification/R7RawSquareOriginCOV20260924.lean
```

The exported declaration audit contains only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no `sorryAx`.

## Scope boundary

This closes the raw square leg and creates actual scalar local log-window laws. It does **not**
identify the two tag measures with a single `Bool × volume` density, reassemble an unbounded
reference law, align manuscript cutoffs, or prove conventional TV/L1 convergence.
