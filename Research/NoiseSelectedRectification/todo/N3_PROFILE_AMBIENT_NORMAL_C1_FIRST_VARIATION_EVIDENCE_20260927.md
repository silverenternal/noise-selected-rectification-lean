# Ambient normal C1 first variation on the periodic profile

`N3ProfileAmbientNormalC1FirstVariation20260927.lean` proves
`profileClassPhysicalPosterior_ambient_normalC1_firstVariation` for the
actual whole-plane normalized periodic-profile posterior. For each fixed
unit bounded-Lipschitz test `test` with a continuous trace `df(s)` of its
normal derivative at `(s,0)`, the first posterior difference quotient tends
to the root-box atomic coefficient divided by the sheet evidence coefficient,
minus the evidence-normalization correction. The theorem permits genuine
normal dependence, including the arctangent normal witness.

The helper `unitBL_normal_derivative_bound` proves `|df(s)| ≤ 1` from the
ambient unit BL hypothesis. The same hypothesis gives the global normal
Lipschitz bound. These discharge two quantitative hypotheses of the already
proved weighted physical first-variation theorem without an extra caller
certificate.

The quantifier is **for each fixed test**. There is no uniform derivative
claim over all ambient C1 unit BL observables. A shared modulus of normal
linearization is absent: smooth approximations to `|h|` rounded on a scale
`o(ε)` have zero normal derivative on the sheet while retaining an order-`ε`
sheet response at noise scale `ε`. The tangential uniform theorem does not
encounter this normal-scale effect.

Focused check: `lake env lean
Research/NoiseSelectedRectification/N3ProfileAmbientNormalC1FirstVariation20260927.lean`.
Both exported declarations report only `propext`, `Classical.choice`, and
`Quot.sound`. This profile result does not close N3's generic original-source
transport and posterior assembly gates; N3 stays `in_progress`.
