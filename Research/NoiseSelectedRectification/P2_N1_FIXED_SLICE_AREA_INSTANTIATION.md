# N1 A3: fixed-slice area formula, fully instantiated

## Status and scope

This note closes **A3 only** in the paper-level proof of NSR-S.  It applies
the injective Euclidean area formula to the already certified fixed target
slice.  It does not assert a normal-tube formula, a reciprocal-normal-Gram
posterior coefficient, or a countable noncompact assembly; those remain A4
and A5/N2 respectively.

The reason for this separation is mathematical, not merely formalisation
engineering: the usual coarea formula is an integral over almost every target
value, whereas the NSR-S posterior is concentrated near one distinguished
target fibre.  The fixed slice below is a concrete compact parametrisation of
that fibre, so the relevant result is the area formula for an injective map.

## The exact local object

Fix a literal stratum point `x` of `data.stratum alpha`.  Write

\[
  K_x=\ker D(\operatorname{derivativeRangeResidual}_x)(x),\qquad
  k=\dim K_x,
\]

and let

\[
  \tau_x(u)=\operatorname{chart}_x^{-1}(r_x,u)
\]

be `inverseTangentSlice data hclean x`.  Here `r_x` is the frozen range
coordinate of the selected rank chart.  For every `0 < delta < 1`, the
kernel-checked theorem

```text
exists_compact_borel_inverseTangentSlice_biLipschitz_area_cell
```

returns a compact Borel set \(C\subset K_x\) such that:

1. \(\tau_x\) is injective on \(C\), and \(\tau_x(C)\) lies in the literal
   stratum—not a selected proxy fibre;
2. for all \(u,v\in C\),
   \[
   (1-\delta)\lVert u-v\rVert
   \le \lVert\tau_x(u)-\tau_x(v)\rVert
   \le(1+\delta)\lVert u-v\rVert;
   \]
3. the actual metric Jacobian
   \[
   J_\tau(u)=\sqrt{\det((D\tau_x(u))^*D\tau_x(u))}
   \]
   is positive, continuous on \(C\), and satisfies
   \(|J_\tau(u)-1|<\delta\).

The third assertion is independent of the secant bound and is supplied by
`exists_owned_closedBall_inverseTangentSliceMetricJacobian_continuous_window`.
This prevents a secant estimate from being silently substituted for an area
density.

## Area-formula application

Identify the finite-dimensional Hilbert space \(K_x\) isometrically with
\(\mathbb R^k\).  The upper secant inequality makes \(\tau_x|_C\) Lipschitz;
the first item makes it injective; compactness makes \(C\) Borel.  Therefore
the injective area formula applies exactly as follows:

\[
  \mathcal H_E^k(\tau_x(C))
    = \int_C J_\tau(u)\,d\mathcal H_E^k(u). \tag{A3.1}
\]

Here \(\mathcal H_E^k\) denotes the project convention
`Measure.euclideanHausdorffMeasure k`.  This convention is compatible with
the Euclidean volume used on the linear coordinate space: the checked
Mathlib theorem
`LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume` gives the
normalisation for a linear coordinate isometry.  If the cited source uses a
constant multiple of \(\mathcal H^k\), that same constant occurs on both
sides of (A3.1), so the displayed project-normalised identity follows after
transporting the coordinate isometry.

The exact analytic input is Leon Simon, *Introduction to Geometric Measure
Theory*, Chapter 2, §3, Theorem 3.3: its injective consequence gives the area
formula for a locally Lipschitz map on a measurable subset of
\(\mathbb R^n\).  After the checked isometric identification of \(K_x\) with
\(\mathbb R^k\), the compact Borel cell is an injective measurable
restriction, so the multiplicity is one.  The map and set listed above match
these hypotheses one-by-one.  This is not an appeal to the coarea formula in
Simon Chapter 2, §7, whose target-level conclusion is only a.e.

Since \(|J_\tau-1|<\delta\), (A3.1) yields the sharp local squeeze

\[
 (1-\delta)\mathcal H_E^k(C)
 \le \mathcal H_E^k(\tau_x(C))
 \le (1+\delta)\mathcal H_E^k(C). \tag{A3.2}
\]

The existing Lean theorem
`setLIntegral_inverseTangentSliceMetricJacobian_squeeze_of_window` already
checks the corresponding integral bounds.  The new point here is the exact
image identity (A3.1), supplied by the explicitly instantiated external area
formula rather than by a Lipschitz inequality.

## What A3 does and does not feed downstream

- It identifies the **tangential** Hausdorff density of a physical fixed
  slice, and makes the target stratum image Borel/rectifiable on every
  certified compact cell.
- It does **not** produce `data.normalGram⁻¹`: that factor belongs to A4,
  where the true residual is rescaled in the normal coordinate.  The base
  linear orientation for that later step remains
  `normDet_rankSelectedNormalRestrictionEquiv_symm_eq_reciprocal_normalGram`.
- It does **not** allow a direct sum over cells.  Such a sum is legal only
  after N2 derives one common `closedGridDerivedIntrinsicGqIntegrand`
  majorant from the F-side budget.

## Verification boundary

Lean checks every local premise above (the actual map, ownership, Borel
domain, injectivity, two-sided metric bounds, and Jacobian window) without
adding an area/coarea axiom.  The final equality (A3.1) is a cited theorem in
the analytic manuscript because current Mathlib exposes Hausdorff image
inequalities but not the nonlinear Euclidean area formula in this form.  This
is a transparent division of labour: no project-local theorem claims more
than the kernel has verified.

## Sources

- L. Simon, *Introduction to Geometric Measure Theory*, Chapter 2, §3,
  Theorem 3.3 (area formula and injective consequence), and Chapter 2, §7
  (coarea, not used at the selected level):
  <https://lwmath.github.io/files/Simon_GMT.pdf>.
- L. Nicolaescu, *The Co-Area Formula*, Theorem 2.1 and its coordinate proof,
  for the reciprocal normal-Jacobian orientation used later in A4:
  <https://www3.nd.edu/~lnicolae/Coarea.pdf>.
