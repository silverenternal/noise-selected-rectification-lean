# R7 escape sign/reference factor audit

`escapePositiveReference` is `escapeReference` restricted to
`Bool × Ioi 0`; `escapeReference` has counting measure on `Bool` and Lebesgue
on the coordinate. Therefore integration against it sums the two branch
integrals; it is not a probability-average reference. The base Jacobian
`escapeSquareLogDensity` is the same on each branch and explicitly contains
`1/(2 sqrt(exp(A r)-1))`, the inverse-square factor. It contains no additional
`1/2` for branch averaging.

`fullEscapeReferenceDensity = escapeSquareLogDensity * escapeInverseDensity`
is consequently a **per-sign density** relative to counting×Lebesgue. The
unsigned r-marginal is obtained only by summing its `true` and `false` values.
A manuscript `q_L(r)` written as a scalar r-density must be identified either
with that sum or, under a separately proved sign symmetry, twice either branch.
It cannot be equated to one branch without a factor convention theorem.

The active TeX equation (17) has no Bool reference in its displayed formula;
current Lean has no theorem declaring whether it denotes summed or per-sign
density. Thus the exact next premise is a manuscript-density convention plus
an explicit full-D sign marginal identity. No limit/TV claim follows.
