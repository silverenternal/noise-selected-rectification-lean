# R7 countable-exhaustion reassembly evidence (2026-09-24)

## Status

**passed — reusable reassembly middleware; R7 global CoV remains blocked at
its local Jacobian interface.**

## Blueprint and implementation

The prior human-facing blueprint is
[`R7_SIGMAFINITE_EXHAUSTION_REASSEMBLY_BLUEPRINT_20260924.md`](R7_SIGMAFINITE_EXHAUSTION_REASSEMBLY_BLUEPRINT_20260924.md).
The registered implementation is
`R7SigmaFiniteExhaustionReassembly20260924.lean`.

It kernel-checks the following atomic facts.

1. `map_eq_of_countable_target_exhaustion`: exact restricted pushforward
   equalities on measurable target windows covering `univ` imply global
   measure equality.
2. `map_eq_of_countable_target_carrier_exhaustion`: the carrier version,
   which additionally requires both measures to be supported on the carrier.
   This makes explicit why an exhaustion of only a proper carrier cannot
   control a measure outside it.
3. `iUnion_positiveEscapeWindow`: the windows
   `Bool × Ioc 0 (n : ℝ)` exhaust `Bool × Ioi 0`.
4. `escapeCandidate_positive_support`: the candidate with-density target is
   supported on that carrier by its restricted reference definition.
5. `squareSign_preimage_positiveEscapeCarrier` and
   `actual_squareSign_positive_escape_support`: for `A > 0`, the actual
   square/sign pushforward is supported on the same carrier.  The preimage is
   precisely `({0} : Set ℝ)ᶜ`; the omitted source singleton has Lebesgue mass
   zero.
6. `R7PositiveWindowTransport.global_escape_base_cov`: a literal family of
   local restricted measure identities now yields the exact equality required
   by `GlobalEscapeBaseCOV.pushforward_eq`.

The reassembly statements have no finiteness or sigma-finiteness hypothesis.
That is deliberate and mathematically material: such assumptions can be used
to establish a **local** change-of-variables theorem, but reassembly itself
uses measure restriction and countable extensionality.  The module name
retains the task's historical “sigma-finite” label, while its theorem states
the sharper required interface.

## Semantic audit of the actual R7 finite-window results

The existing facts

- `map_escapeBaseMap_squareSign_source_Icc`, and
- `map_escapeBaseMap_squareSign_sourceNeg_Icc`

prove transports from separately supplied finite source measures to
`Measure.map escapePosBranch (target (Icc a b))` and its negative analogue.
They do **not** prove the field
`R7PositiveWindowTransport.local_eq`, whose left side is the restriction of
`r7TaggedSquareSignReference` to the literal preimage of
`Bool × Ioc 0 n`, and whose right side is the restriction of
`escapePositiveReference.withDensity escapeSquareLogDensity` to that window.

In particular, no theorem yet identifies the finite branch target measures
with the candidate square-plus-log Jacobian density relative to
`count × volume`.  Thus the checked finite transports cannot instantiate
`R7PositiveWindowTransport`, and this module constructs no inhabitant of that
structure.  It therefore proves no `GlobalEscapeBaseCOV`, conventional TV,
or `L¹` convergence statement.

## Verification

Completed after registration:

```text
lake env lean Research/NoiseSelectedRectification/R7SigmaFiniteExhaustionReassembly20260924.lean
lake build Research.NoiseSelectedRectification.R7SigmaFiniteExhaustionReassembly20260924
```

The registered focused build completed all 8,836 targets.  The module's
`#print axioms` reports for all seven exported facts list only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorry` or custom axiom appears.
