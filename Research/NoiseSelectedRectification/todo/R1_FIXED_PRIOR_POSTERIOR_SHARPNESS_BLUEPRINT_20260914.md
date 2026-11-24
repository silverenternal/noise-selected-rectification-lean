# R1-S fixed-prior posterior sharpness bridge

This node continues the fixed, noise-independent atomic prior from
`R1_FIXED_PRIOR_RESIDUAL_SPIKES_BLUEPRINT_20260913.md`.  It does not change
the prior, residual, or noise sequence.

The present Lean target separates the two logically different parts of the
counterexample.

1. A real posterior singleton mass is the selected raw likelihood mass
   divided by the full raw evidence; normalization of the fixed finite prior
   cancels exactly.
2. If the genuinely measured full raw evidence is at most the selected raw
   mass plus `competingMassUpper`, that singleton posterior mass tends to
   one.  The conclusion is then transferred to every fixed residual/noise
   tail event containing the selected atom eventually.

The second statement is a fully formal algebraic/asymptotic bridge.  The
remaining analytic frontier is deliberately explicit: establish the stated
full-evidence upper bound from the continuous baseline and all *other*
atoms.  In particular, this node does not turn that bound into a theorem
premise of an NSR-S result, and it does not claim Gaussian-prior
compatibility or a completed counterexample before the measure decomposition
is checked.
