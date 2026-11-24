# R7 raw joint square-fibre `ENNReal` evidence

Module: `R7TargetJointSquareFibreENNReal20260924.lean`.

`scalarPolynomialPhaseCoefficientSq_pos_of_pos` proves coefficient positivity
from `t > 0`. The exported joint-fibre theorem then unfolds the raw joint
density, proves measurability of the literal target-square section, applies
`lintegral_const_mul`, and invokes
`lintegral_r7TargetSquareDensity_univ_eq_gaussianFactor`.

Its conclusion is exactly the outer square Gaussian `ENNReal.ofReal` factor
times the explicit raw normal-fibre Gaussian factor. It is not normalized and
does not establish a full posterior marginal, `q_L`, uniformity, Scheffé, or
TV.
