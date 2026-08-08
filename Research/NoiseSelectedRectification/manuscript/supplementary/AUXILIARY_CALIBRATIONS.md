# Supplementary material: auxiliary formalized calibrations

This file is not part of the JMAA main manuscript.  It records formalized
auxiliary calculations and their exact boundaries.  None is used in the proof
of the uniformly-separated profile posterior-selection theorem.

## S1. Variable-Jacobian calibration

For (E(x,y)=e^{-x}y), the normalized standard-Gaussian residual posterior
satisfies

\[
 \int\phi\,d\widetilde\mu_\varepsilon\to
 \frac{\int_\mathbb R\phi(s,0)e^{s-s^2/2}\,ds}
 {\int_\mathbb R e^{s-s^2/2}\,ds}
\]

for bounded continuous (phi).  The proof uses the exact global change of
variables ((x,y)=(s,\varepsilon e^s v)), whose Jacobian is
\(\varepsilon e^s\), while (E(s,\varepsilon e^s v)=\varepsilon v).
This is a calibration of the usual prior-over-normal-Jacobian mechanism, not
a novelty claim.  Lean evidence:
`P1VariableJacobianPosteriorLaw.lean`.

## S2. Certified physical-atlas reassembly

Given a physical tube allocation, one integrable geometric certificate for
its allocated cells, local change-of-variables limits, literal complement
decay, and constant-one reassembly on a positive live base set, the
certified-atlas theorem derives bounded-Lipschitz convergence of the actual
normalized posterior laws, a countable tail, an eventual evidence floor, and
normalized-observable convergence.  It does not construct these inputs from
an arbitrary noncompact fibre.  Lean evidence:
`P1CertifiedPhysicalAtlasTheorem.lean` and
`P1DerivativeLinkedPhysicalAtlasBridge.lean`.

## S3. Radial and fixed-refresh records

The radial countable-circle package realizes an exact Euclidean
(pi/J) coefficient, a summable fixed-atlas complexity tail, and an actual
ambient posterior-law limit.  The escaping construction supplies the
opposite sharpness phenomenon.  The separate radial-twist package proves a
fixed-positive-refresh, fixed-centre terminal-field limit only; it does not
assert characteristic tracking, zero-refresh generators, RLF, or Brenier
selection.

| Package | Permitted statement |
| --- | --- |
| Variable-Jacobian fibre | Calibration only |
| Certified physical atlas | Conditional reassembly theorem |
| Radial complexity pair | Realised sharpness pair; no universal equivalence |
| Fixed-refresh radial twist | Fixed-centre terminal-field limit only |
