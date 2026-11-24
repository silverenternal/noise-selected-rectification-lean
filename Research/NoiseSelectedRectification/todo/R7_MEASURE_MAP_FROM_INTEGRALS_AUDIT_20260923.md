# R7 finite measure-map bridge audit — 2026-09-23

## Checked result

`R7MeasureMapFromIntegrals20260923.lean` kernel-checks
`map_eq_of_indicator_integral_eq`.  For a measurable map `T : A → B`, it
proves

\[
  \operatorname{map}(T,\mu)=\nu
\]

provided all three following inputs are present:

1. `μ univ ≠ ⊤` and `ν univ ≠ ⊤`;
2. `T` is measurable;
3. for every measurable `s : Set B`, the Bochner integrals of the two literal
   indicator functions agree:
   \[
     \int 1_{T^{-1}s}\,d\mu=\int 1_s\,d\nu.
   \]

The Lean proof applies `Measure.ext`, rewrites with `Measure.map_apply` and
`integral_indicator_one`, then uses `ENNReal.toReal_eq_toReal_iff`.  It uses
the total-mass assumptions to eliminate exactly the two bad alternatives in
that equivalence (`0 = toReal ⊤` and `toReal ⊤ = 0`).  The theorem reports
only Lean's standard `propext`, `Classical.choice`, and `Quot.sound` axioms.

## Why the current full square COV does not instantiate it

`R7FullSignSquarePushforward20260923.lean` gives a two-branch real
**Bochner-integral** formula on the full half-lines.  It does not provide
finite source and target measures, or the required arbitrary-Borel indicator
identity as an `ENNReal` statement.  On an infinite-measure set, its real
indicator integral is `μ.real s = (μ s).toReal = 0` when `μ s = ⊤`; hence an
equality of such Bochner integrals can be the uninformative equality `0 = 0`.
It cannot establish equality of the underlying `ENNReal` masses.

A valid next use is a square-coordinate window bounded away from zero and
bounded above.  That route must construct the two finite restricted measures,
prove the indicator formula there (or an equivalent `lintegral`/`withDensity`
COV), and only then invoke this bridge.  It also still needs the product
auxiliary-coordinate construction, null-zero-fibre treatment, normal
Radon--Nikodym factor, and identification with the actual R7 posterior laws.

## Disposition

This is a reusable finite-window bridge, not a sign-square `Measure.map`
theorem and not an NSR-S/R7 physical-law conclusion.  R7 remains
`priority_unverified`; no 00→05 parent task is completed or promoted.
