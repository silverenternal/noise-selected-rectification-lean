# Uniform ambient common-Taylor posterior first variation (2026-09-27)

`N3ProfileAmbientUniformPosteriorFirstVariation20260927.lean` proves a **whole-plane physical posterior** theorem, `profileClassPhysicalPosterior_ambient_commonTaylor_uniform_firstVariation`. For each periodic simple-root profile, fixed `K≥0`, and `η>0`, one sufficiently small positive-noise range works simultaneously for every ambient unit bounded-Lipschitz observable `f` paired with a continuous normal trace `df` satisfying `|df|≤1` and the **same** global Taylor inequality

`|f(s,h)-f(s,0)-h df(s)| ≤ K h²`.

The conclusion is uniform convergence of the posterior first difference quotient to the explicit root-atom term divided by the first sheet evidence coefficient minus its evidence-normalization correction. The theorem uses the literal whole-plane profile density and posterior expectation. Its unnormalized intermediate theorem, `ambient_physicalNumerator_uniform_twoTerm`, applies the new physical moving-sheet uniform remainder and the existing uniform root-box and cemetery estimates to one exact three-region decomposition. The scalar two-term evidence theorem, common sheet/root coefficient bounds, and uniform normalization algebra then supply one posterior threshold for the whole indexed test class.

The Taylor modulus is an explicit regularity restriction; ambient unit BL alone does not provide one common quadratic remainder. This is a periodic-profile theorem, not a generic NSR-S canonical allocation theorem. It does not assert uniformity over all ambient C¹ tests with test-dependent moduli or a total-variation first derivative.

Focused `lake env lean Research/NoiseSelectedRectification/N3ProfileAmbientUniformPosteriorFirstVariation20260927.lean` passed. Printed axioms for both new theorems are only `propext`, `Classical.choice`, and `Quot.sound`.
