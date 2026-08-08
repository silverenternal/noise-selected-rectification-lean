# O4 adversarial prior-art gate: regular coarea limit is not P1 novelty

Status: **partial primary-source check, not a novelty clearance** (2026-08-05).
This note is an early hostile screen. O4 remains pending until there is one
finished theorem and a theorem-by-theorem expert review.

## Critical comparator found

Xu, Wu, Zeng, Paisley and Zhao, *The Right Measure for Physics-Constrained
Generation: A Co-Area Correction for Posterior-Consistent PDE Inverse
Problems*, [arXiv:2606.04804v3](https://arxiv.org/abs/2606.04804), is a June
2026 cs.LG preprint, not a verified pure-mathematics journal publication.
Its Assumption 1 takes a `C²` constraint map whose Jacobian has full row rank
`m` at **every** point of the zero fibre; the displayed set-up therefore has
one regular codimension `m` manifold, not a union of rank-selected strata.
Its Theorem 1 states weak convergence of the residual-noise posterior to the
Hausdorff law with density

\[
 \pi(x)\,\ell(y\mid x)\,[\det(DF(x)DF(x)^*)]^{-1/2}.
\]

The paper derives this by regular coarea plus an approximate identity. Its
statement and proof sketch are visible in the authors' HTML version, at
[Assumption 1 and Theorem 1](https://arxiv.org/html/2606.04804#S5.SS1) and
[the coarea proof](https://arxiv.org/html/2606.04804#A1). This source makes
one claim boundary non-negotiable:

> P1 may not claim novelty for the regular full-row-rank coarea/Fixman
> posterior limit, its `pi/J` density, or a projection-versus-residual
> comparison.

### Exact reading record and unresolved comparison

The HTML source explicitly says that its prior density is continuous and
strictly positive only in a neighbourhood of the regular fibre, and its
Theorem 1 is written under that Assumption 1 alone.  Its theorem statement
does not display a countable-atlas summability condition, an allocated-tube
trace, a cross-stratum incidence estimate, or a noncompact near-level-set
tail condition.  This is a *statement-level observation*, not an assertion
that the authors' proof is invalid: Appendix A must still be read line by
line for an implicit integrability/localization hypothesis or a convention
that makes the global posterior normalization automatic.

The final comparison must therefore have two distinct rows, which may not be
merged:

1. Even if their regular theorem is globally valid with no extra tail
   condition, P1 must strictly exceed it through its proved variable-rank
   strata, physical allocation, and sharp noncompact law.
2. If their proof uses an unrecorded global localization, P1 may emphasize a
   *derived, checkable* intrinsic tail condition only after proving that it
   actually suffices and after obtaining external review; an omission in a
   preprint is not evidence of novelty by itself.

## Exact remaining separation P1 must prove

| Dimension of comparison | Xu et al. regular theorem | Required P1 separation |
| --- | --- | --- |
| Rank on the limiting fibre | Full row rank `m`; one regular codimension `m` manifold | A countable union of clean strata with `rank DF=r_j`, allowing `r_j<m` and competing codimensions. |
| Leading law | One full-rank coarea law | Minimum-normal-codimension selection and a named ambient bounded-Lipschitz posterior law. |
| Noncompactness | The displayed theorem does not expose a countable-atlas/tail criterion | Derive tightness from one intrinsic weighted tube-complexity integral; do not add a `Summable` envelope. |
| Overlaps and branch ownership | No variable-rank physical-tube allocation/trace statement in the theorem statement | Prove physical allocation, normal traces, and cross-stratum incidence do not change the `pi/J` limit. |
| Sharpness | No inspected failure theorem for clean local asymptotics without global tightness | Give an actual smooth posterior with escaping near-level mass or prove the proposed criterion sharp enough to exclude it. |

The first row is the central non-subsumption obligation. A countably disconnected
**regular** fibre alone is not enough: Xu et al.'s theorem may already cover it
if its integrability assumptions apply. Likewise, writing the standard
rectangular factor on a single rank-deficient chart is not a theorem until the
global variable-rank law and its tightness mechanism are proved.

## Other screened comparators

* Schillings--Schwab, [*Scaling limits in computational Bayesian
  inversion*](https://www.numdam.org/item/M2AN_2016__50_6_1825_0/) studies
  small observation-noise asymptotics around a **unique** MAP/reparameterized
  posterior. It is useful for asymptotic discipline, but not evidence for a
  multi-stratum coarea law.
* Fatalov, [*On the Laplace Method for Gaussian Measures in a Banach
  Space*](https://doi.org/10.1137/S0040585X97986539), treats sharp Gaussian
  asymptotics with a one-dimensional minimizing manifold. It is a serious
  Morse--Bott comparator, but it does not by itself verify a countable
  variable-codimension posterior-disintegration theorem.
* Federer’s coarea theorem is infrastructure, not novelty. It is an external
  analytic bridge with its precise use recorded in
  `O2NonlinearCoareaDisintegrationProofBridge.md`.

## Required next reading before any claim

1. Read Xu et al.'s Appendix A proof line by line; tabulate every local and
   global integrability condition, then state whether P1 strictly extends it
   or merely repackages it.
2. Read the closest noncompact Laplace/Morse--Bott and singular-learning
   theorems at theorem level, not abstract level. Record theorem number,
   topology, compactness/properness, rank and tail hypotheses.
3. Search specifically for: `variable-rank coarea posterior`, `stratified
   small-noise posterior`, `countable clean fibres Laplace`, and `escaping
   near-level posterior`. A missing keyword hit is not a novelty proof.
4. Reject the P1 paper route if the final theorem reduces to the full-rank
   regular result above, assumes a summable chart majorant, or lacks a
   geometrically realized sharpness failure.

## Consequence for the de novo project

This literature finding changes no runtime mechanism by itself. It does make
the mathematical-to-algorithmic translation more precise: a regular,
single-branch coarea correction is established background; any branch-aware
operator extracted from P1 must earn its additional complexity by handling
rank-deficient, multi-branch, or unresolved-tail situations that the regular
theorem does not settle.
