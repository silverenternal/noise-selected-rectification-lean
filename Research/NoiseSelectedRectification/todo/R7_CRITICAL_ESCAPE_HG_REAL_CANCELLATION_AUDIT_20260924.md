# R7 critical escape real-factor cancellation — semantic audit

The proved object is `criticalEscapeHGRealFactor`, a newly explicit real
product matching the real contents of the internal per-sign density on its
positive escape carrier. The theorem takes `u>0` and the exact positive
`K_L(1/2)` premise.

It does not rewrite `criticalEscapeHGDensity` itself: that object uses
`ENNReal.ofReal` factorwise and an `ENNReal` inverse. No factorwise
nonnegativity/`ofReal`-multiplication/inverse bridge has been supplied here.
It also supplies no relation `u=A*r`, no cutoff/root hypothesis, no TeX
`q_L` identification, no reference-measure assertion, and no integration,
limit, Scheffé, or total-variation conclusion.
