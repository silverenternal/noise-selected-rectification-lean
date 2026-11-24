# R7 critical equation-(17)-like density — audit

`criticalEquation17LikeDensity` is a new Lean definition on `Bool × ℝ`, using
the same density for both Boolean signs and value zero on `r ≤ 0`. Its
reference convention is therefore explicit: counting sign times Lebesgue,
restricted by the density's positive carrier. The equality proved here is to
the actual Lean `fullEscapeReferenceDensity`, not to an external TeX object.

The proof uses only finite real `L`, `A > 0`, `r > 0`: the physical
normalizer identity
`Zphys = exp(-L)/sqrt(2*pi) * K`, the literal scale `exp(-L)`, and the
critical coefficient identity. It assumes no natural-index/root sequence and
proves no root alignment, TeX-reference transport, `q_L` identification,
uniform convergence, Scheffé, or TV statement.
