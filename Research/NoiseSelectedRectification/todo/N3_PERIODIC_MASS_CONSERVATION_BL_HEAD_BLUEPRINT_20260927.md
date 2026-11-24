# Periodic BL finite head from scalar conservation (2026-09-27)

## Atomic question

Can conservation of the *actual* selected-cell likelihood coefficients give
one finite initial head for every unit bounded-Lipschitz test of the literal
periodic posterior, without invoking the separately proved selected physical
tail estimate?

## Checked answer

`N3PeriodicMassConservationBLHead20260927.lean` first proves an exact
finite-noise identity: full Gaussian-prior evidence minus the finite sum over
the original selected cells is precisely the likelihood of the literal
physical complement. It then uses the already proved periodic full-evidence
limit, fixed-cell limits, and coefficient conservation to choose one head
whose normalized complement mass is small. Positivity of the full-evidence
coefficient supplies the denominator floor; the existing literal posterior
complement inequality gives uniform error for all unit bounded-Lipschitz
tests. Focused Lean replay and both printed-axiom checks pass using only
`propext`, `Classical.choice`, and `Quot.sound`.

This is an **alternative proof route** for a periodic BL finite-head conclusion
already available through direct physical-tail estimates. It retains the
explicit `hnonescape` premise for the actual canonical selected allocation;
it neither constructs that premise nor proves generic NSR-S owner-`G_q`
physical transport. No new publication priority is claimed for this atom.
