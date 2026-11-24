# G2-2 global physical-tail obligation audit

Date: 2026-09-12

## Scope

This note isolates the remaining implication in G2-2.  The intrinsic budget
only supplies a summable sequence of literal stratum masses

\[
 M_\alpha=\int_{S_\alpha}G_q^{\rm closed}\,d\mathcal H^{d_\alpha}.
\]

The required promotion is a *uniform physical-cell estimate*: for one
constant `C` and one scale `a ε` (independent of the allocated cell), every
allocated cell `E_{\alpha,j}(ε)` must satisfy

```text
∫ x in E_{α,j}(ε), residualGaussianLikelihood data ε x ∂μ
  ≤ C * profileScale ε * Mα.
```

The bounded-test version must use the same `E_{α,j}(ε)` and the same `C`.
After summing over cells, this estimate is what turns the `Mα` tail into a
physical posterior tail.  It is stronger than measurability, countability,
or a per-cell estimate with a constant depending on `(α,j)`.  Crucially, the
same `Mα` cannot be charged independently to infinitely many subcells `j`.
The required bridge must use either an allocated budget `m_(α,j)` satisfying

```text
∫_{E_{α,j}(ε)} L_ε dμ ≤ C * profileScale(ε) * m_(α,j),
∑_j m_(α,j) ≤ Mα,
```

or a grouped owner-cell estimate

```text
∫_{⋃_j E_{α,j}(ε)} L_ε dμ
  ≤ C * profileScale(ε) * Mα.
```

Without one of these two interfaces, summing the displayed per-cell estimate
over `j` is an invalid repeated-owner overcount.

## Failed implication (minimal countermodel)

The implication

```text
summable (Mα)  ⇒  uniformly bounded physical-cell integrals
```

is false without a bridge hypothesis.  Take one literal stratum label `α`
with `Mα = 1`, and a countable family of pairwise disjoint measurable cells
`E_j` (for example intervals of lengths `2⁻ʲ`).  Equip the physical
integrand on `E_j` with the constant value `2ʲ`; then

```text
∫_{E_j} 2ʲ dLebesgue = 1
```

does not yet violate a bound, so multiply the value to `j·2ʲ` instead.  The
cell integrals are then `j`, while the sole intrinsic mass remains `Mα=1`.
Thus no constant `C` can satisfy `∫_{E_j} … ≤ C Mα` for all `j`.  Even if a
per-cell constant happened to exist, charging `Mα` once per `j` would still
not yield an owner-tail bound.  The construction preserves disjointness and
measurability; it fails only the
missing relation between the physical integrand and `G_q`.

The same logical gap occurs with local charts: a cellwise area/change-of-
variables proof can produce constants `C_{α,j}`.  Unless the normal Jacobian,
inverse-chart distortion, Taylor remainder, and Gaussian normal integral are
all dominated by the *same* `G_q` with a uniform coefficient, the sequence
`C_{α,j}` can play the role of `j` above.  Summability of `Mα` alone cannot
absorb it.

## Exact missing Lean-facing node

The next bounded theorem should have hypotheses exposing this dependency,
rather than hiding it in an `Admit` or an unquantified constant:

```text
∀ α j ε, 0 < ε → ε ≤ ε₀ →
  integral (allocatedCell α j ε) (residualGaussianLikelihood data ε)
    ≤ C * profileScale ε * m_(α,j),
∀ α, ∑_j m_(α,j) ≤ Mα
```

and the identical statement after multiplying the integrand by a bounded
test `φ`.  Its proof must cite a fixed-level area/coarea identity and a
uniform `G_q` distortion bound.  The current declarations in
`P2NSRSCanonicalCellDistortion.lean` provide only cellwise determinant bounds;
they do not provide the displayed uniform estimate.  Therefore this note
strengthens `P2_G2_GENERIC_BRIDGE_BLOCKER.md` without changing G2-2's status.

## Status

This is a blocker refinement, not a theorem: G2-2 remains `in_progress`.
No global physical-tail or posterior theorem is claimed.

## Fixed physical pointwise-envelope route retired (2026-09-13)

The stronger alternative of dominating the normalized likelihood pointwise
on a fixed physical cell by one finite envelope is false near a regular
quadratic peak. `P2GaussianPhysicalEnvelopeObstruction.lean` proves the
rational-noise a.e. contradiction and its direct `Spec` consequence.
See `G1_2_MINEA_MAJORANT_TRANSLATION_EVIDENCE_20260913.md`.
The displayed **integral** budget is the intended remaining obligation;
Minea's Theorem 3 produces such budgets via rescaled normal variables, not
via a fixed physical pointwise envelope.
