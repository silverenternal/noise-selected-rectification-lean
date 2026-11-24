# Lean Tonelli automation for the G1/G2 section interface

Status: passed as a formal measure-theory atom.  This does not close G1-2,
G2-1, or G2-2.

## Checked atom

`P2NormalTubeFubiniDiscovery.lean` now proves
`lintegralOn_productSubcell_eq_iterated_normalSections`.  For a Borel set
`B : Set (A x T)` and a measurable nonnegative weight `W`, it gives the exact
identity

```
integral_B W d(mu.prod nu)
  = integral_A (integral_{ {t | (a,t) in B} } W(a,t) dnu) dmu.
```

The proof uses this robust Mathlib sequence:

1. `rw [<- lintegral_indicator hB]` to replace a set integral by an indicator;
2. `MeasureTheory.lintegral_prod _ (hW.indicator hB).aemeasurable` for Tonelli;
3. `hB.preimage (measurable_const.prodMk measurable_id)` to construct each
   Borel section; and
4. `lintegral_indicator hsection _` to return to the literal section integral.

This avoids attempting to establish section measurability through tactic
search.  In particular, `fun_prop` does not currently solve a
`MeasurableSet {t | (a,t) in B}` goal, while the explicit preimage proof does.

## Targeted use

The next genuine G2-2 proof node should state a measurable, charge-preserving
physical redistribution into coordinate subcells and prove a bound on the
inner literal normal-section integral.  This atom then supplies the outer
integration without new Fubini work.  `P2ProductSectionDomination.lean` is
the stronger special case when a full containment in `N x T0` has already
been derived.

The least-index allocation countermodels still rule out manufacturing that
section bound from Borel allocation alone: a positive-volume allocated piece
can have an empty own zero slice.  Thus automation removes only the analytic
bookkeeping, and the remaining premise is exactly the live geometric bridge.

## Validation

Run from the Lake root:

```sh
lake env lean Research/NoiseSelectedRectification/P2NormalTubeFubiniDiscovery.lean \
  -o /tmp/P2NormalTubeFubiniDiscovery.olean
```

This passed on 2026-09-15.  The printed theorem depends only on `propext`,
`Classical.choice`, and `Quot.sound`.
