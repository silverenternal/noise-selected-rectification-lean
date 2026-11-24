# Fixed-normal reciprocal composition evidence

`P2FixedNormalReciprocalComposition.lean` combines existing
`continuous_fixedNormalGramFactor` with
`exists_pos_radius_fixedNormalGramFactor_pos_on_ball` and proves
`continuous_fixedNormalGramFactor_reciprocal`: one derived positive-radius
ball carries a continuous reciprocal fixed-normal Gram field.

Final focused check succeeded (exit 0); #print axioms reports only
propext, Classical.choice, Quot.sound. SHA-256:
`98f2927a6cdf16182b615901de415a6dce60aca95428b3db08713351ff69cc1b`.
This applies to the fixed base normal space. It does not identify the field
with live `data.normalGram` without the existing kernel-equality premise.
