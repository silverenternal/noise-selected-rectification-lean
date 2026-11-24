# R4 branch-adapted algebraic-kernel zero-order obstruction: blueprint

**Claim.** For every real separation `l`, the literal kernel from the
display-(13) prelude is not Lebesgue integrable at contact orders `m=n=0`:

```text
¬ Integrable (fun y => h 0 0 l y) volume.
```

**Reason.** Natural-zero powers make both polynomial factors equal to one, so
the kernel is the nonzero constant `exp (-1/2)` on all of `ℝ`. Lebesgue volume
of `univ` is infinite.

**Lean atoms.** First prove the exact pointwise reduction
`h_zero_zero_eq l y`. Assume integrability, transport it across that equality
to the constant function, apply `integrable_const_iff`, reject its zero
alternative using `Real.exp_pos`, and reject finite volume using
`Real.volume_univ`.

**Scope gate.** This establishes only the necessary order condition for a
future global `integrable_h` theorem: its hypotheses must exclude `(0,0)`.
It proves neither nonintegrability for one-zero-order pairs nor integrability
for positive orders, and does not alter the active positive-order producer,
display (13), display (14), any normalized law, or R4 status.
