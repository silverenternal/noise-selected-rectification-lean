# R7 physical (L^1)-map instantiation audit — 2026-09-23

Status: **blocked at the first model-specific definition; no theorem was added.**

This audit was performed for the requested direct attempt to instantiate
`R7PhysicalCoordinateL1MapTransport20260923.physical_coordinate_l1_eq_critical_tail_of_map`.
It does **not** refute the existence of such an instantiation.  It records why
the current registered R7 objects do not supply the required data, and why
introducing a convenient density here would create an unsupported candidate.

## Checked interfaces

Focused replay passed:

```sh
lake env lean Research/NoiseSelectedRectification/R7PhysicalCoordinateL1MapTransport20260923.lean
lake env lean Research/NoiseSelectedRectification/R7FullPosteriorCoordinateBridge20260923.lean
```

Each printed axiom report contained only `propext`, `Classical.choice`,
and `Quot.sound`.

The transport theorem requires, for every index `n`,

```text
κ, μ, Ξ, p_n, q_n, coordinateError_n
Measurable Ξ
Measure.map Ξ κ = μ
|p_n(Ξ a) - q_n(Ξ a)| = coordinateError_n(a)          κ-a.e.
∫ coordinateError_n dκ =
  2 * criticalPostRootTailMass(n,T) / normalizer(n).
```

The final equality is an equality of a **physical density discrepancy**, not
merely a normalizer/tail identity.

There is also a necessary scale choice.  The literal physical normalizer is
`scalarPhysicalIteratedNormalizer n (1/2)`, while the checked identity
`scalarPhysicalIteratedNormalizer_eq_exp_neg_scale_mul_K` gives

`Z_n = exp(-n) / sqrt(2*pi) * scalarEquation49K n (1/2)`.

Consequently the `normalizer n` in the API's tail formula cannot be silently
called the physical `Z_n`: the critical tail is in the equation-(49)
rescaled convention.  A valid instantiation must derive the cancellation of
this prefactor in the normalized physical density error and use the resulting
coordinate normalizer explicitly.  It may not combine a physical `Z_n` with
a scalar tail written in the `K_n` convention.

## Available literal objects

The current model does provide the following verified components.

| object | exact status |
|---|---|
| `scalarPhysicalReferenceMeasure` | literal `volume.prod volume` on `(x,y)` |
| `scalarPhysicalPosteriorDensity L beta` | defined and nonnegative |
| `scalarPhysicalPosteriorMeasure L beta` | a normalized `withDensity` law; its mass is one |
| `r7NormalSkewMap` then `squareSignJointMap` | exact posterior pushforward to `r7NormalizedFullTaggedTargetMeasure` |
| `criticalPostRootTailMass n T` | an `Ioi (T n)` integral of `criticalActualIntegrand (n : ℝ)` |

The last two facts have incompatible directions for the requested API: the
registered posterior statement is a pushforward **from** the physical
posterior to a tagged target law.  The API asks for a reference `κ` and a
map **to** the measure on which the physical densities `p_n,q_n` are
evaluated.  Reversing the square/sign map requires a measurable inverse
including the two branches, its zero-fibre convention, and the correct
Radon--Nikodym/Jacobian identity.  None is currently defined as a common
reference-measure transport.

## First missing datum: the actual candidate

A repository-wide exact-name search found `scalarPhysicalPosteriorDensity`
only in its defining/object files and no R7 definition of a corresponding
head-truncated (or other limiting) physical candidate density on
`ℝ × ℝ`.  The generic
`R7BranchJointPosteriorCommonMeasure20260923.physicalCandidateDensity` is
only `rawCandidate / normalizer` on an arbitrary `Bool × X` measure; it
does not instantiate a scalar R7 raw candidate or a physical branch
disintegration.

Thus neither `q_n` nor `coordinateError_n` can be supplied from current
objects.  Selecting `q_n = p_n` would make the left integral zero and would
require every nontrivial `criticalPostRootTailMass n T` to vanish exactly,
which is not a theorem and is generally false for a positive tail integral.

## Why an unnormalised restriction is not a valid shortcut

The natural future candidate is the posterior normalized after restricting to
a head such as the preimage of `0 < x² ≤ T_n`.  If `f ≥ 0`, `Z = ∫f`,
`H` is the head, and `Z_H = ∫_H f`, then the probability candidate is
`f 1_H / Z_H`, not `f 1_H / Z`.  Provided the relevant integrals exist,

```text
∫ |f/Z - f 1_H/Z_H| = 2 (Z - Z_H)/Z.
```

The tempting same-normalizer truncation `f 1_H/Z` instead has mass
`Z_H/Z`, so it is a subprobability when the tail is nonzero.  It cannot be
called a posterior candidate law or turn `physicalDensityTV` into total
variation.  This shows exactly why the candidate's head renormalization must
be part of the missing `hcoordinate`/tail proof.

## Required next construction

To unblock the API without changing its semantics, a new atom must:

1. define the selected-root physical head
   `H_n = { (x,y) | 0 < x² ∧ x² ≤ T n }` and the raw head density;
2. prove its positive finite mass and define the **separately normalized**
   physical candidate density;
3. construct a branch-tagged common coordinate reference measure, including
   both signs and the square Jacobian;
4. prove the density difference formula with the head-renormalization term;
5. connect the physical tail and physical normalizer to the same
   equation-(49) scale, prove cancellation of the common
   `exp (-n) / sqrt (2*pi)` factor, and then identify the remaining integral
   with `criticalActualIntegrand n` and `criticalPostRootTailMass n T`.

Only then can the existing map-transport theorem be instantiated.  The
registered equation-(49) normalizer identity integrates out the fibre and
does not by itself prove items 2--4.

