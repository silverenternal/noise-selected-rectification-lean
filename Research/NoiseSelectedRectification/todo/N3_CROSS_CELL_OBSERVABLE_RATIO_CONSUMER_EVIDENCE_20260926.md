# N3 cross-cell observable ratio consumer evidence (2026-09-26)

## Checked artifact

`N3CrossCellObservableRatioConsumer20260926.lean` proves
`tendsto_toReal_compl_cell_observable_div_zero_of_null_gap`.

## Statement

For a fixed allocation and noise level, assume the promoted whole-region gap
is contained in a measurable null set, the source cross-cell remainder is
bounded by a finite `R n` with `R n → 0`, and a nonnegative observable is
bounded a.e. by a finite `B`.  If a comparison denominator `den n` tends to a
strictly positive finite limit `D`, then

```
toReal (∫⁻_{univ \ cell n} φ ∂μ) / den n → 0.
```

The proof composes the preceding ENNReal-to-real tail adapter with the
positive-denominator ratio lemma.  Thus the theorem consumes the real tail
directly at the normalized-ratio interface.

## Boundary

This is source-space analytic middleware.  It does not identify a physical
cell image, establish Hausdorff/coarea transport, produce the cross-cell
estimate, or prove a posterior denominator limit.  Those remain explicit
caller obligations in the blocked N3 fixed-cell interface.

## Verification

Focused command:

```text
lake env lean Research/NoiseSelectedRectification/N3CrossCellObservableRatioConsumer20260926.lean
```

The declaration uses only the trusted axioms `propext`, `Classical.choice`, and
`Quot.sound`.
