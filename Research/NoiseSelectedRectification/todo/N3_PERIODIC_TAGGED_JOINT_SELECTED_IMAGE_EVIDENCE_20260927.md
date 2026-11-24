# Tagged joint image of the original selected periodic allocation (2026-09-27)

Module: `Research/NoiseSelectedRectification/N3PeriodicTaggedJointSelectedImage20260927.lean`.

The image coordinate type is `(ℝ × ℝ) ⊕ (ℝ × ℝ)` and the owner type is `ℕ ⊕ ℕ`. A left owner `n` retains the original `periodicSelectedSheetCell hnonescape hne n` and uses the exact open-sheet image under `nonlinearSheetChart`. A right owner `n` retains the original canonical allocated owner intersected with `originalSelectedIsolatedPairSet hnonescape hne` and uses `isolatedCOVChart`. The same `hnonescape` and `hne` hypotheses are passed through both branches. No equality or disjointness of the untagged `H` and `K` coordinates is assumed.

`taggedJointImage_eq_branches` identifies the tagged owner union with the sheet image union in `Sum.inl` and the original isolated physical subunion image in `Sum.inr`. `taggedJointImageEvidence_eq_original` is the exact finite-noise identity: the branchwise image-density integrals, with the common Gaussian normalizing constant, equal the sum of the original selected physical sheet-cell posterior integrals and the original isolated-pair subunion posterior integral. It follows from the existing cellwise sheet change-of-variables identity and the isolated countable owner-image assembly and change-of-variables identity. The evidence is defined branchwise using each summand's Lebesgue measure; no untagged union integral is claimed.

`taggedJointImageEvidence_le_first_second_order` combines the existing sharp selected-sheet `O(ε)` budget with the isolated subunion `O(ε²)` likelihood budget, keeping the latter's explicit coefficient and the same common normalizer. It makes no claim about a larger unselected physical region.

Verification: `lake env lean Research/NoiseSelectedRectification/N3PeriodicTaggedJointSelectedImage20260927.lean` exits successfully. The module's `#print axioms` output for the image identity, exact evidence identity, and combined bound lists only `propext`, `Classical.choice`, and `Quot.sound`; none uses `sorryAx`.
