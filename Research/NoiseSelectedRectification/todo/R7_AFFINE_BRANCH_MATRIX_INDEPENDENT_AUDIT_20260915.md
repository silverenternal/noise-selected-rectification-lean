# Independent adversarial audit: affine branch fixed-matrix bridge

Date: 2026-09-15

Status: **pass for the stated finite-dimensional fixed-matrix kernel;
manuscript boundary correctly limits what this proves.**

This is an independent check of
`R7AffineBranchFixedMatrixPhaseBridge.lean` and the proof-boundary paragraph
in `manuscript/r2_beta_phase/log_tail_main.tex`.  It does not establish the
branch-fixed polynomial-phase theorem, its cutoff asymptotics, priority,
novelty, journal fit, or submission readiness.

## Objects and hypotheses actually checked

For a natural number `q`, a real square matrix
`A : Matrix (Fin q) (Fin q) ℝ`,
positive precision `s > 0`, and centre `c`, the Lean kernel is

```text
K(A,s,c;x) = exp[-s |A(x-c)|^2 / 2].
```

Here `gramEnergy A` is the squared Euclidean norm of `A(x-c)`.  The two
branch theorems additionally require `det APlus != 0` and `det AMinus != 0`.
Thus their denominators are positive.  The affine centres are arbitrary and
can differ by branch.  No branch-dependent centre occurs in a denominator.

The theorem named `inverseDeterminantWeight_eq_iff_abs_det_eq` is even valid
without nonsingularity: real inversion is injective as an involution,
including at zero.  Positivity and the mass-ratio statements, appropriately,
do require nonzero determinants.

## Independent calculation of the common normalizer

Put

```text
C(q,s) = (2 pi)^(q/2) / (sqrt(s))^q,
w(A)   = |det A|^(-1).
```

The substitution `u = sqrt(s) A(x-c)` has absolute Jacobian
`(sqrt(s))^q |det A|`, while translation by `c` preserves Lebesgue volume.
Consequently

```text
integral K(A,s,c;x) dx
  = (2 pi)^(q/2) / [(sqrt(s))^q |det A|]
  = C(q,s) w(A).                                                (A1)
```

This agrees exactly with
`commonPrecisionNormalizer q s * inverseDeterminantWeight A` in Lean.  In
particular, the scalar precision is not inverted: increasing `s` decreases
the mass by `s^(-q/2)`.  The formula also has the correct `q = 0` value one.
The Lean source obtains (A1) from the previously checked scaled square-matrix
Gaussian integral and a measure-preserving translation; it does not silently
replace Euclidean volume with a product-norm measure.

## Ratio, determinant direction, and fairness

For two nonsingular matrices, let `MPlus = C w(APlus)` and
`MMinus = C w(AMinus)`.  Since `C`, `w(APlus)`, and `w(AMinus)` are positive,

```text
MPlus / (MPlus + MMinus)
  = w(APlus) / [w(APlus) + w(AMinus)].                          (A2)
```

Hence the positive branch is weighted by the **inverse** absolute determinant,
not by its determinant.  This matches the inverse-fibre Jacobian in the
manuscript's equation (58).  A direct check with `APlus = 2 I_q` and
`AMinus = I_q` gives `2^(-q)/(2^(-q)+1)`, confirming the orientation of the
ratio.

For positive weights `u,v`, `u/(u+v)=1/2` iff `u=v`.  With
`u=|det APlus|^(-1)` and `v=|det AMinus|^(-1)`, inversion gives

```text
u = v  iff  |det APlus| = |det AMinus|.                         (A3)
```

This is precisely the final Lean iff theorem.  It has both necessary
nonsingularity hypotheses, so neither the ratio nor the fairness equivalence
has an unaccounted zero denominator.  The separate sum theorem has the same
positive-denominator derivation and correctly gives one.

## Manuscript comparison and proof boundary

The fixed two-branch manuscript extension defines
`a_s = |det A_s|^(-1)`.  Its exact fibre inverse-Jacobian is likewise `a_s`,
and its limiting sign mass is `a_s/(a_+ + a_-)`.  Thus the Lean atom and the
manuscript agree on the determinant direction, the common-factor cancellation,
and the fair-sign criterion.

They are not the same integral.  The Lean result is an exact integral of
`K` against Euclidean volume at a fixed positive precision.  The manuscript
uses a standard Gaussian-product prior, a polynomial phase depending on `x`,
and a small parameter `epsilon`.  In particular it requires its own
determinant factorisation in (55), branchwise coordinate change in (58), and
cutoff/total-variation analysis.  The paragraph headed "Reproducibility and
proof boundary" in `log_tail_main.tex` expressly excludes all four steps.
That wording is accurate and prevents the Lean calibration from being cited
as a formal proof of the manuscript theorem.

## Reproduction

Executed from repository root:

```sh
lake build Research.NoiseSelectedRectification.R7AffineBranchFixedMatrixPhaseBridge
lake env lean Research/NoiseSelectedRectification/R7AffineBranchFixedMatrixPhaseBridge.lean
```

The target replayed successfully.  The printed axiom boundaries for all five
exported bridge theorems contain only `propext`, `Classical.choice`, and
`Quot.sound`.

No Lean-module correction is required.  This audit leaves R7
`priority_unverified` and does not change any gate status.
