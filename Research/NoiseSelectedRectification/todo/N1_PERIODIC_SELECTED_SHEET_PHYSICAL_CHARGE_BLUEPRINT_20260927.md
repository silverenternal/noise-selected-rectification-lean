# N1 periodic canonical sheet physical charge (2026-09-27)

## Exact local producer

For the actual nonlinear periodic residual
`F(s,y)=(y sin(πs), y(y−1))`, the literal sheet tube has `|y|≤1/2`.
There `|y−1|≥1/2`, so the true residual energy is at least `y²/4`.
Its physical Gaussian-prior likelihood density therefore obeys

```
periodicPosteriorDensity ε (s,y)
  ≤ exp(−s²/2) exp(−y²/(8ε²)),      ε>0.
```

For any measurable `S⊆periodicSheetTube` and measurable tangent base
`B⊆ℝ` with `S⊆B×ℝ`, product integration gives the true physical charge

```
∫_S periodicPosteriorDensity ε
  ≤ 2ε (∫ℝ exp(−u²/2)du) (∫_B exp(−s²/2)ds).
```

`N1PeriodicSelectedSheetPhysicalCharge20260927.lean` proves both statements
and instantiates `S` as the **original canonical selected cell** pulled
back by `pairToPlane`, intersected with the literal physical sheet tube.
The latter theorem retains `hnonescape` and requires only an externally
specified measurable `B_n` containing that whole off-fibre sheet subcell's
tangent projection. It uses no frozen zero-section surrogate.

## Countable budget route

`N1BoundedTangentProjectionMultiplicity20260927.lean` proves, for any
measurable `B_n`, common tangent weight `G≥0`, and overlap multiplicity
`m(s)=∑_n 1_{B_n}(s)`, that

```
∑_n ∫_{B_n} G ≤ ∫ m G.
```

It supplies two sufficient budgets: a uniform finite `m≤M` with
`M∫G<∞`, or a variable envelope `m≤H` with `∫HG<∞`. In either case the
real-valued cell charges are summable, and the checked NSR-S assembly theorem
gives a uniform normalized tail **when the corresponding whole-cell local
inequality is supplied**.

## Remaining producer

The canonical selected cells are disjoint in physical space, but their
tangent projections need not be disjoint. The new overlap theorem replaces
that false shortcut with an exact quantitative obligation: construct
measurable tangent bases containing each whole canonical selected sheet
subcell and show the Gaussian-weighted projection multiplicity is finite.
The current periodic compact-head theorem instead proves an eventual tail
without such per-cell coefficients. The isolated/cemetery part is outside
the rank-one sheet estimate and must be handled separately. Thus no full
`N1_GENERIC_PHYSICAL_COAREA` closure is claimed.
