# R4 branch-selected weight integrability blueprint

Date: 2026-09-24

Fix real `δ,L` and a real-valued function `ρ`. Define

```text
q(y) = ρ(δ · nearestContact(L,y)).
```

The selector equals `0` on the Borel set `|y| ≤ |y-L|` and equals `L` on its
complement. Hence `q` is the two-valued Borel function with values `ρ(0)`
and `ρ(δL)`; no global continuity or measurability hypothesis on `ρ` is
needed for this fixed-parameter fact. Its absolute value is bounded by
`max(|ρ(0)|, |ρ(δL)|)`.

Combine that bound with the already certified `Integrable (h m n L)` for
positive natural contact orders to obtain `Integrable (q · h)`.  Also expose
interfaces for nonnegative values and a common upper bound at the two
physical contacts, for later branch arguments.

This task stops before any selected-contact Hölder inequality, selected law,
normalization, total variation, or display (14) conclusion.
