# Periodic full-evidence coefficient positivity and source audit

The proved exact expansion is
`E(ε) = L ε + A ε² + o(ε²)` as `ε↓0`, where `L` is the explicit-sheet
Gaussian integral times the standard two-dimensional prior normalizer and
`A` is the explicit-isolated-box Gaussian theta-type series.

Lean positivity needs no new asymptotics. `L>0` follows from the existing
strictly positive sheet limit integral and the strictly positive Gaussian
normalizer. Each isolated coefficient is `exp(-((index i)^2+1)/2)/π>0`;
the series is already summable, so `tsum_pos` at `i=0` gives `A>0`.

Priority audit should target the precise claim, not only broad themes:
an actual normalized Gaussian-prior likelihood/evidence for a periodic
mixed-codimension residual, with one codimension-one sheet, countably many
isolated codimension-two roots, and a nonzero `ε²` coefficient after the
sheet's `ε` term is removed. Search public primary papers/preprints for
the exact model and theorem; distinguish general Laplace/coarea asymptotics,
singular Bayesian learning, and mixed-dimensional evidence formulas from
this explicit coefficient. Record source title, authors, year, DOI/arXiv
identifier, primary URL, specific theorem/equation, and search limits.
Do not claim novelty or priority from absence of a search hit.
