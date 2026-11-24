# R7 physical normal-window exhaustion evidence — 2026-09-23

## Scope

`R7PhysicalNormalWindowExhaustion20260923.lean` proves a finite-to-unbounded
window statement for the **literal unnormalised scalar physical raw measure**.
It uses the Borel normal-coordinate windows

```text
W_n = { (x,y) : -n <= a_beta(x) y / exp(-L) <= n }.
```

The result is a mass-exhaustion atom.  It does not identify the full
square/sign/normal-coordinate pushforward, reassemble its finite square
branches, define a target probability measure, or imply total variation.

## Checked theorems

* `measurableSet_r7NormalWindowNat` proves each `W_n` is Borel.
* `monotone_r7NormalWindowNat` proves `W_m ⊆ W_n` for `m ≤ n`.
* `iUnion_r7NormalWindowNat` proves `⋃ n, W_n = univ`.  This uses only that
  the literal normal coordinate is real-valued: for every value `u`, an
  integer `n` satisfies `|u| ≤ n`.
* `tendsto_r7PhysicalRaw_normalWindow_mass` applies
  `MeasureTheory.tendsto_measure_iUnion_atTop` with the already checked
  `scalarPhysicalRawMeasure_isFinite` certificate:

  ```text
  raw.restrict W_n (univ) -> raw(univ).
  ```

* `tendsto_r7PhysicalRaw_normalWindow_mass_to_integral_normalizer` combines
  that statement with the existing product-density/Fubini identity to obtain

  ```text
  raw.restrict W_n (univ) -> ENNReal.ofReal(Z_phys(L,beta)).
  ```

  The normalizer here is the existing
  `scalarPhysicalIteratedNormalizer`; its strict positivity was previously
  checked in `R7ScalarPhysicalPosteriorObjects20260923`.

No new domination estimate is needed for this exact finite-measure monotone
exhaustion.  A later limit that transports the **target measures** through
square/sign coordinates still needs R7-COV-4 reassembly and its own
measure-level identification; this atom cannot supply it.

## Focused verification

From the Lake root:

```sh
lake env lean Research/NoiseSelectedRectification/R7PhysicalNormalWindowExhaustion20260923.lean
```

The command exited `0` on 2026-09-23.  Both printed axiom reports contain
only `propext`, `Classical.choice`, and `Quot.sound`; a focused search found
no `sorry` or `sorryAx` in the new module.

## Registration

Deliberately unregistered in this atom task: no edits were made to
`lakefile.lean` or `scripts/NSRTrustedBoundary.lean`.  Registration and a
full replay remain a parent integration decision.
