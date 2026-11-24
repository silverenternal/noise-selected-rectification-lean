# Generic selected-posterior BL consumer from real mass conservation

## Atomic statement

For one actual NSR-S selected allocation under its explicit canonical
nonescape hypothesis, assume the normalized full likelihood tends to a
positive real `L`, each fixed selected-cell normalized likelihood tends to
`charge n`, and `HasSum charge L`. Then one original initial-index selected
head approximates the *literal posterior* for every unit bounded-Lipschitz
test with one shared eventual error bound.

## Dependency and proof skeleton

Use the already proved abstract mass-conservation finite-head lemma, the
finite-head integral identity for the actual disjoint allocation, and the
literal posterior complement inequality. Split full evidence into head and
complement before dividing. Use positivity of `L` for an eventual full-
evidence denominator floor. No separately assumed physical-tail estimate
enters this consumer.

## Scope and failure gate

The theorem must retain all three analytic premises and `hnonescape`.
Moving-index escape defeats the conclusion if `HasSum charge L` is omitted.
The theorem is a reusable dependency bridge, not a producer of generic
coarea/owner-`G_q` transport, real coefficients, or canonical nonescape.
It also does not claim a new numerical periodic BL result.

## Checked implementation (2026-09-27)

`N3GenericMassConservationBLConsumer20260927.lean` now proves the exact full-evidence minus original selected finite-head integral identity, then the generic uniform BL conclusion at any scale `epsilon^q`. It retains `hnonescape`, nonempty zero fibre, a probability prior, positive limiting full coefficient `L`, full-evidence convergence, every fixed-cell convergence, and `HasSum charge L`. The selected head `Finset.range N` is independent of the unit bounded-Lipschitz test. The proof uses coefficient conservation for a finite-head error, the exact integral split over the same selected cells, an eventual evidence floor from `L>0`, and the literal posterior complement inequality. No periodic geometry or separate physical-tail premise enters the generic theorem.

Focused replay: `lake env lean Research/NoiseSelectedRectification/N3GenericMassConservationBLConsumer20260927.lean` exits 0. Both printed theorems have only `propext`, `Classical.choice`, and `Quot.sound`. This remains a conditional consumer; none of the three analytic premises is produced here.
