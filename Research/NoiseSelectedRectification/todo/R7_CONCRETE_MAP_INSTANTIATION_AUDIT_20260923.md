# R7 concrete physical-coordinate-map instantiation audit — 2026-09-23

## Disposition

**In progress at the branch-aware weighted COV endpoint.** The literal
physical density, finite mass, Fubini normalizer, positive normalizer, and
normalized physical density are now registered in
`R7ScalarPhysicalPosteriorObjects20260923.lean`. A few fixed-dimensional
R7 modules contain genuine coordinate changes, but no existing module proves
the required weighted pushforward for that normalized law into
`R7PhysicalCoordinateL1MapTransport20260923` and proves its measure-level
hypotheses for the scalar critical-tail coordinate.  In particular, no current
result instantiates
`physical_coordinate_l1_eq_critical_tail_of_map` with an actual R7 posterior
and an actual R7 candidate.

This is a concrete API finding, rather than an assertion that the desired
transport is false.  The missing construction can be stated exactly and is a
suitable next Lean target.

## What is available and checked

Focused replay from the Lake root passed on 2026-09-23:

```sh
lake env lean Research/NoiseSelectedRectification/R7PhysicalCoordinateL1MapTransport20260923.lean
lake env lean Research/NoiseSelectedRectification/R7FixedMatrixNormalCoordinateExpectation20260921.lean
lake env lean Research/NoiseSelectedRectification/R7LogTailScalarEquation49Normalizer.lean
```

All printed reports use only `propext`, `Classical.choice`, and `Quot.sound`.

There are two genuine but narrower coordinate results:

1. `R7AffineTiltedMatrixCOV.lean` proves an exact determinant-weighted
   integral change of variables for a fixed invertible matrix.  Its source
   theorem is an integral formula for **continuous** test functions, derived
   from `Real.map_matrix_volume_pi_eq_smul_volume_pi`; it is not an exported
   equality of the posterior reference measures used by the R7 TV interface.
2. `R7FixedMatrixNormalCoordinateExpectation20260921.lean` proves that the
   fixed Jacobian-compensated Gaussian density has the expected normal
   coordinate integral, again for continuous observables.  It is a fixed
   finite-dimensional Gaussian branch result.  It does not define a moving
   critical-log-tail posterior/candidate pair or an `L1` discrepancy.

The scalar side is also real: `R7PhysicalNormalizerPhaseBridge20260918.lean`
defines `scalarPhysicalIteratedNormalizer` as the literal iterated Gaussian
integral, and `R7LogTailScalarEquation49Normalizer.lean` proves the resulting
`t = x^2` normalizer identity.  `R7CriticalLogTailEndpointComposition20260923.lean`
defines `criticalPostRootTailMass` and proves it vanishes along selected roots.
Those results concern a normalizer and an unnormalised scalar tail; they do not
construct a physical density difference.

## Why the existing maps cannot discharge the interface

To instantiate the map theorem at a given index `n`, the repository needs
explicit choices satisfying all of the following:

```text
A, X, κ, μ, Ξ, posterior_n, candidate_n, coordinateError_n
Measurable Ξ
Measure.map Ξ κ = μ
|posterior_n(Ξ a) - candidate_n(Ξ a)| = coordinateError_n(a)  κ-a.e.
∫ coordinateError_n dκ = 2 * criticalPostRootTailMass(n,T) / normalizer_n.
```

The current source defines the actual posterior density and literal physical
reference measure, but not the branch-aware target reference/density or its
weighted `Measure.map` equality. The candidate and exact coordinate-tail
identity remain separate later obligations.

The fixed-matrix coordinate map cannot be substituted silently:

- an invertible matrix sends Lebesgue volume to a determinant multiple, so an
  unweighted `Measure.map Ξ volume = volume` is generally false;
- a translation is volume preserving, but it only transports a fixed Gaussian
  coordinate and supplies no `t=x^2` quotient/branch density;
- `t=x^2` is two-to-one off zero.  The normalizer reduction correctly uses an
  even-function integral identity, but that is not a pushforward theorem for
  an arbitrary posterior-candidate difference.  Any direct construction must
  include both signs (or the corresponding weighted quotient measure).

Thus neither the matrix COV theorem nor the scalar square-coordinate theorem
supplies the `hmap`, `hcoordinate`, or `hcoordinate_tail` hypotheses required
by the R7 map transport theorem.

## Precise next atom

Define, for the literal scalar `d=1, A=1, beta=1/2` model, the actual
normalized joint physical law on `(x,y) : ℝ × ℝ` and the normalized
head-truncated candidate on the same space.  Then prove a branch-aware map
formula through

```text
(x,y) ↦ (t=x², sign(x), y)
```

(or first integrate `y` with an explicit Tonelli/Radon--Nikodym theorem).
The coordinate measure must carry the `t^(-1/2)` factor and the two-sign
multiplicity.  The target theorem should identify the *full* discrepancy,
including the candidate's head renormalization, with the actual post-root
scalar tail.  Only after probability masses and that exact equality are
proved may `physicalDensityTV` be called total variation and the existing
map interface be instantiated.

The current normalizer identity alone cannot prove that statement: it is an
identity after integrating the likelihood, while the requested result is an
absolute difference of two normalized physical densities.
