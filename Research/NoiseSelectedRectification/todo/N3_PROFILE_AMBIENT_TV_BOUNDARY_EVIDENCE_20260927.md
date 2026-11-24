# Profile-class ambient topology boundary (2026-09-27)

## Verified mathematical statement

For every periodic simple-root profile and every real noise parameter `ε`
(hence every `ε > 0`), let `P_ε` be the **genuine normalized full-plane
Gaussian posterior** defined in
`N3ProfileTangentialPhysicalAtomlessness20260927.lean`. Let `P_0` be the
probability measure obtained by pushing the already normalized tangential
sheet density through `s ↦ (s, 0)`. The new file
`N3ProfileAmbientTVBoundary20260927.lean` proves:

1. `P_ε({(s,0):s∈ℝ}) = 0` and `P_0({(s,0):s∈ℝ}) = 1`. Thus `P_ε ⟂ P_0`.
2. The Jordan total-variation measure of the signed difference
   `P_ε.toSignedMeasure - P_0.toSignedMeasure` is **exactly** `P_ε + P_0`.
   Its mass on the full plane is `2`; the probability-TV convention (half
   that mass) is `1` for every noise level. This is an equality for the
   entire measures, not only a lower bound from one event.
3. For every unit bounded-Lipschitz test, integrals against `P_ε` tend to
   integrals against `P_0` as `ε ↓ 0`, using the pre-existing genuine
   profile-class full-posterior BL limit and a newly proved integral bridge.

This identifies a sharp topology boundary: ambient weak/BL convergence
coexists with maximal total-variation separation. It does **not** strengthen
the existing quantitative BL rate or close the unrelated N1/N2 global
allocation interfaces.

## Formal evidence

Focused command from repository root:

```text
lake env lean Research/NoiseSelectedRectification/N3ProfileAmbientTVBoundary20260927.lean
```

Result: exit `0`, no warnings. The four `#print axioms` lines for mutual
singularity, full variation mass, probability TV, and BL convergence report
only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or custom
axiom is used. This is a focused build; the file still needs registration in
`lakefile.lean` and a repository-wide build by the integration owner.
