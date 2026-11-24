# Conditional actual selected-tail theorem from matching-scale incidence occupancy

## Purpose and exact sets

The structural F-side theorem in
`N2CanonicalSelectedBoundaryOwner20260927.lean` identifies, for each
original selected cell `S_n`, the explicit zero-incidence set `T_n` made
from its own allocated zero slice, its canonical source frontier, and the
strictly earlier allocated zero owners. For `κ>0`, `t>0`, and the literal
initial-index selected tail `S_{≥N}`, define the **single physical union**

```
I_N(t) = ⋃ n≥N, (S_n ∩ Metric.thickening (κ*t) T_n).
```

Each point is measured once in `I_N(t)` even when multiple `T_n` overlap.
This is an epsilon-scale physical incidence tube, not a new atlas and not a
sum of per-cell chart coefficients.

## New hypotheses, isolated

The conditional theorem takes exactly two quantitative inputs, both on the
actual canonical allocation:

1. **Uniform matching-scale localization.** For every selected index `n`,
   sufficiently small `t>0`, and `z∈S_n` with `‖residual z‖≤t`, one has
   `z∈Metric.thickening (κ*t) T_n`. The proved fixed-cell theorem only gives
   a threshold `level_n(r)` for a fixed radius `r`; it does not yield this
   uniform linear-in-`t` statement.
2. **One-time owner incidence charge.** There are real `C_N→0` such that
   `μ.real (I_N(t)) ≤ C_N*t^q` at every `0<t≤δ/2`. This must eventually be
   derived from intrinsic owner `G_q` or a common physical transport. The
   theorem does not assume a separately summable sequence of atlas-cell
   coefficients.

The first input implies
`S_{≥N}∩{‖residual‖≤t} ⊆ I_N(t)` pointwise, using
only the definition of the original selected tail. The second input then
gives exactly the physical sublevel condition of
`N2RestrictedSublevelGaussianTail20260926` on the *same tail set*.

## Output and proof atoms

For every `η>0`, a fixed initial index `N` exists such that, uniformly for
all sufficiently small positive `epsilon`, the true residual-Gaussian
likelihood of `S_{≥N}`, divided by `epsilon^q`, is below `η`.

1. Prove the set inclusion above with explicit `T_n` and `I_N(t)`.
2. Apply measure monotonicity to obtain the rank-power sublevel bound on the
   literal selected tail.
3. Apply the existing Gaussian shell theorem with the literal residual and
   Gaussian prior. Retain the positive `δ`, exponent `q`, and `C_N→0` in the
   declaration.

## Failure gate and status

This is a conditional *consumer*. If either matching-scale localization or
the one-time incidence charge is merely postulated for a new generic atlas,
it does not close generic N2. The previous rectangle countermodel shows why
charging only `S_n∩zeroFibre` fails: the earlier-owner/frontier terms cannot
be discarded. A future F-side producer must control `I_N(t)` from the same
`F`, source enumeration, and intrinsic owner budget without adding hidden
summability.

`N2CanonicalIncidenceOccupancyTail20260927.lean` proves the actual set
inclusion and the conditional uniform Gaussian tail, with both new
quantitative hypotheses displayed in its theorem statement. Focused replay
from the repository root:

```
lake env lean -o .lake/build/lib/lean/Research/NoiseSelectedRectification/N2CanonicalSelectedBoundaryOwner20260927.olean Research/NoiseSelectedRectification/N2CanonicalSelectedBoundaryOwner20260927.lean
lake env lean Research/NoiseSelectedRectification/N2CanonicalIncidenceOccupancyTail20260927.lean
```

Both commands passed. The printed axioms for the two new declarations are
only `propext`, `Classical.choice`, and `Quot.sound`; neither has `sorryAx`.
Conditional tail theorem: passed. Uniform matching-scale localization and
the intrinsic owner `G_q` producer of the incidence charge: open.
