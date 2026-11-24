# N2 source-to-physical transport obstruction (2026-09-26)

Module: `N2SourcePhysicalTransportObstruction20260926.lean`

The theorem `source_integral_bound_does_not_imply_physical_mass_bound` gives a
minimal countermodel: the source measure is zero, so every source integral is
zero, while an unrelated physical Dirac measure assigns mass one to the whole
space. Therefore source Gaussian/G_q bounds cannot imply physical Hausdorff or
COV bounds without an explicit measure-transport/Jacobian hypothesis.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/N2SourcePhysicalTransportObstruction20260926.lean
```

The companion theorem `not_forall_source_zero_implies_physical_zero` states the
same boundary in direct logical form: no universally quantified implication
from zero source integral to zero physical total mass is provable without a
relation between the measures.
