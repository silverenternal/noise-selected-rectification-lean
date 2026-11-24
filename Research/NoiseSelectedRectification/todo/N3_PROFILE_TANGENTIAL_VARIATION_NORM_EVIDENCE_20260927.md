# N3 physical tangential first variation: total-variation lower bound

Lean source: `N3ProfileTangentialVariationLower20260927.lean`.

For every profile and every real `ε` (hence every positive `ε`), write
`ν_ε = ε⁻¹(P_ε^tan − S) − C`, where `P_ε^tan` is the actual physical
tangential posterior, `S` is the sheet measure, and `C` is the signed first
correction. The existing root-set theorem establishes
`ν_ε(repeatedRoots) = −A_g/L_g`, with `A_g/L_g > 0`. The new file proves

`ENNReal.ofReal (A_g/L_g) ≤ ν_ε.variation repeatedRoots ≤ ν_ε.variation univ`

and proves `ν_ε.variation` finite, so also

`A_g/L_g ≤ ν_ε.variation.real univ`.

`variation.real univ` is Mathlib's **full total-variation mass**, with no
factor of `1/2`. If a probability-distance convention defines TV distance
as half the full variation of a difference, the corresponding lower bound
uses that factor. The displayed theorem concerns the signed *scaled error*,
not a claim that this error is a difference of probability measures.

Validation: `lake env lean Research/NoiseSelectedRectification/N3ProfileTangentialVariationLower20260927.lean`
passed. `#print axioms` for the real total-variation theorem reported only
`propext`, `Classical.choice`, and `Quot.sound`; there is no `sorry` or
project axiom in this declaration's dependency list. This establishes the
named TV-norm obstruction; it does not by itself prove convergence in another
metric or extend the physical model beyond the profile hypotheses.
