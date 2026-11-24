# N1 affine candidate-complement asymptotic evidence (2026-09-24)

Scope: active second-stage N1/G2 only.

`N1AffineC1LiveCandidateComplementAsymptotic20260924.lean` proves on the
literal moving candidate complement:

- complete numerator mass equals the same prior's likelihood set integral;
- a residual-energy floor gives the bound `exp (-delta/(2*epsilon^2))`;
- a uniform positive floor forces raw complement mass to zero;
- exact containment of the promoted near-level allocated region in the same
  candidate union forces the genuine normalized posterior complement mass to
  zero as `epsilon -> 0+`.

The containment is not presently available from safe-core coverage. Candidate
radii depend on `epsilon`, so pointwise zero-fibre neighbourhoods do not yield
it automatically. Focused replay and the registered aggregate replay passed;
the trusted closure uses only the standard three foundations.
