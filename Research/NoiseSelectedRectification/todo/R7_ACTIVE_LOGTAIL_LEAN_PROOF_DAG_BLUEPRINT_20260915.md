# R7 active log-tail Lean proof DAG: equations (49)--(57) (2026-09-15)

Status: **in_progress; implementation blueprint, not evidence that the active
manuscript theorem is formalized.** This document maps the exact active
fixed-matrix and branch-fixed-matrix log-tail displays to registered Lean
atoms, then identifies the earliest missing common bridge. It does not change
the execution ledger, manuscript claim language, novelty record, journal-fit
record, or submission status.

## Source boundary and target equations

The target is the active source, rather than the separate quartic local model:

- `manuscript/r2_beta_phase/log_tail_fixed_matrix_polynomial_phase_extension.tex`,
  lines 31--57: (49)--(52), followed by the joint-density display (53) and
  its critical-coordinate display (54);
- `manuscript/r2_beta_phase/log_tail_branch_fixed_matrix_polynomial_phase_extension.tex`,
  lines 63--81: (55)--(57), followed by the branch joint-density display
  (58).

Equations (49)--(54) concern one fixed invertible `A`; equations (55)--(57)
are the two fixed matrices `A_+`, `A_-` applied separately on the two
half-lines.  The displayed conventional proof assumes finite `d >= 1`, a
fixed invertible real square matrix (or two such matrices), and a standard
Gaussian product prior.  No vertex below permits a singular matrix, a moving
matrix field, changing codimension, or a general NSR-S posterior.

The active manuscript itself states the current formal boundary at
`log_tail_main.tex:200--205`: its Lean calibration does **not** formalize the
Gaussian-product tilt, determinant factoring in (55), the coordinate change
in (58), cutoff asymptotics, or total variation.  Therefore ordinary
manuscript proofs and their independent audits are useful specifications, not
Lean completion evidence.

## Registered Lean inputs, with their actual scope

| ID | Registered module and checked theorem | Supplies | Does not supply |
| --- | --- | --- | --- |
| L0 | `R7MatrixGaussianKernelReduction.lean`, `pushedNormalEnergy_eq_gramEnergy` | Pointwise `|Ay|^2 = y^T(A^T A)y` and fixed-matrix kernel rewriting. | Gaussian integration or a prior-weighted density. |
| L1 | `R7MatrixGramDeterminantLeanAtom.lean`, `det_transpose_mul_self`, `sqrt_det_transpose_mul_self` | `det(A^T A)=det(A)^2` and `sqrt(det(A^T A))=|det A|`. | The determinant of `I+sA^T A` or its Gaussian integral. |
| L2 | `R7SquareMatrixPrecisionGaussianIntegral.lean`, `integral_exp_neg_precision_half_gramEnergy_euclidean` | Lebesgue integral of `exp(-s y^T A^T A y/2)` for `s>0`. | Multiplication by the standard Gaussian prior `phi_d(y)`. |
| L3 | `R7StaticMatrixPolynomialPhaseNormalizerAtom.lean`, `integral_staticMatrixFibreLikelihood_eq_epsilon_div` | The same *unprioritized* Lebesgue fibre mass with scale `epsilon/a`. | The conditional Gaussian-product integral required by (49). |
| L4 | `R7LogTailScalarGaussianNormalizer.lean`, `integral_scalarStandardGaussian_mul_scalarLogTailFibreLikelihood` | The prior-weighted identity only for literal `d=1`, `A=1`. | Any nontrivial matrix or dimension. |
| L5 | `R7MatrixSoftCutoffLeanAtom.lean` and `R7DiagonalGramSoftCutoffBridge.lean` | Scalar and diagonal-product soft-cutoff inequalities. | `D_A(s)=det(I+e^s(A^T A)^{-1})^{-1/2}` for a non-diagonal matrix. |
| L6 | `R7AffineTiltedMatrixCOV.lean` and `R7AffineBranchFixedMatrixPhaseBridge.lean` | Fixed affine Lebesgue COV and inverse-determinant branch-ratio algebra. | The Gaussian-product tilt, (55), (58), cutoff limits, or TV. |

Thus L0--L3 are insufficient to derive (49): they calculate a Lebesgue
normal-fibre integral, while (49) first integrates the **product** of the
standard Gaussian prior and the likelihood. L4 proves that product integral
only in the scalar identity case.

## Earliest missing common bridge: GP-Fibre

The first missing bridge is a high-dimensional Gaussian-product conditional
integral.  It precedes every equation (49)--(57) and is the next admissible
Lean target.

### Lean-facing statement

Use `E = EuclideanSpace R (Fin d)`, Euclidean Lebesgue volume, and define

```text
phi_d(y) = exp(-||y||^2 / 2) / (2*pi)^(d/2)
gram_A(y) = dotProduct (A *ᵥ y) (A *ᵥ y).
```

For `d : Nat`, any real square matrix `A : Matrix (Fin d) (Fin d) R`, and
`s >= 0`, formulate first without invertibility:

```lean
theorem integral_standardGaussian_mul_exp_neg_half_smul_gram
    (A : Matrix (Fin d) (Fin d) ℝ) {s : ℝ} (hs : 0 ≤ s) :
  (∫ y : EuclideanSpace ℝ (Fin d),
      standardGaussianDensity d y *
        Real.exp (-(s * gramEnergy A (WithLp.ofLp y)) / 2))
    = (Matrix.det (1 + s • (Aᵀ * A))) ^ (-(1 : ℝ) / 2)
```

The implementation may use an explicitly coercive/invertible matrix theorem
first, provided its result is stated in a determinant form matching the
right-hand side.  It must keep the `A=0` case valid if the public statement is
as above: then both sides equal one.  A companion specialization, with
`hdet : A.det != 0`, `a>0`, and `epsilon>0`, should be the exact input used by
(49):

```lean
theorem gaussianPrior_fibre_integral_logTail
    (A : Matrix (Fin d) (Fin d) ℝ) (hdet : A.det ≠ 0)
    {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
  (∫ y, standardGaussianDensity d y *
      Real.exp (-(((a / ε)^2) * gramEnergy A (WithLp.ofLp y)) / 2))
    = Matrix.det (1 + ((a / ε)^2) • (Aᵀ * A)) ^ (-(1 : ℝ) / 2)
```

The precise matrix notation can be adapted to Mathlib's identity matrix and
matrix action APIs.  It must not silently replace `det(I+sA^T A)` by a
product of diagonal entries unless the matrix has been explicitly assumed
diagonal.

### Dependencies and proof route

```mermaid
flowchart TD
  L0[L0 Gram exponent] --> GP[GP-Fibre prior x likelihood integral]
  L1[L1 Gram determinant algebra] --> GP
  L2[L2 positive-precision Lebesgue Gaussian mass] --> GP
  L4[L4 scalar regression] -. regression only .-> GP
  GP --> DF[DF determinant factoring]
  L1 --> DF
  DF --> R49[R49 exact x-to-t normalizer identity]
  R49 --> SC[SC full matrix soft-cutoff bounds]
  SC --> AS[AS root and three normalizer asymptotics]
  R49 --> JD[JD fixed-matrix joint-density COV]
  AS --> TV[TV three rescaled laws via Scheffe]
  JD --> TV
  R49 --> B55[B55 branch half-line reassembly]
  SC --> B57[B57 branchwise asymptotics]
  B55 --> B58[B58 branch joint-density COV]
  B57 --> BTV[Branch TV/sign law]
  B58 --> BTV
```

A sound implementation route is:

1. Combine the two exponents pointwise into
   `exp (-((||y||^2 + s * gram_A y)/2))` using L0.
2. Identify the resulting positive definite quadratic form as
   `I + s A^T A`.  This needs a matrix-to-continuous-linear-map bridge and a
   positive-definite Gaussian integral theorem, or a proved linear COV
   derivation.  L2 alone is not enough because it omits the `I` term.
3. Prove its Gram normalization is `sqrt(det(I+s A^T A))`; normalize by
   `(2*pi)^(d/2)`.  Explicitly prove positivity before applying negative real
   powers.
4. Regression-reduce `d=1, A=1` to L4, yielding
   `(1+(a/epsilon)^2)^(-1/2)`.
5. Only after GP-Fibre compiles, carry out determinant factoring:

   ```text
   det(I + exp(-S) C)^(-1/2)
    = exp(d*S/2) |det A|^(-1)
      det(I + exp(S) C^(-1))^(-1/2).                         (DF)
   ```

   This is the missing direct Lean predecessor for the conventional
   calculation in (49) and (55), not an already certified consequence of L1.

## Equation-by-equation remaining DAG

| Manuscript equation | Required Lean vertex | Immediate dependencies | Completion evidence |
| --- | --- | --- | --- |
| (49) | `R49`: Fubini/Tonelli for Gaussian product tilt; invoke GP-Fibre pointwise; prove DF; perform `t=x^2` two-half-line COV and all constants. | GP-Fibre, DF, measurability/integrability lemmas. | A compiled theorem whose literal left side is `Z_A(epsilon)` and literal right side is `epsilon^d K/(sqrt(2*pi)*abs(det A))`. |
| (50) | `SC`: non-diagonal spectral/determinant cutoff bounds for `D_A`. | Positive definiteness of `C=A^T A`, spectral theorem or proved matrix inequalities. | Two compiled inequalities with the exact `tr(C^-1)/2` and `abs(det A) exp(-d*s/2)` factors and sign hypotheses. |
| (51) | `ACrit`: critical cutoff comparison, yielding `K=log(1+T_L)+O(1)`. | R49, SC, formal root identity and improper-integral bounds. | A quantified bounded-error statement, not an informal `O(1)`. |
| (52) | `ASub`: subcritical relative-strip asymptotic. | R49, SC, formal root-scale and regular-variation estimates. | A literal `T_L^(-kappa)*K -> 1/kappa` theorem. |
| (53) | `JD`: measurable invertible fibre COV for `(x,y)->(x,w)` and density normalization. | R49/GP-Fibre, affine matrix COV, product-measure COV. | A theorem giving the exact displayed `(x,w)` density, including no residual determinant. |
| (54) | `JCrit`: critical signed-coordinate density COV and pointwise limit. | JD, ACrit, one-dimensional log-coordinate COV. | A normalized density theorem plus a.e. limit. |
| (55) | `B55`: apply R49 independently to `A_+` and `A_-`, split at zero, and retain one `a_s=abs(det A_s)^(-1)` only. | R49, half-line integral reassembly. | Exact branch normalizer equality. |
| (56) | `BSC`: instantiate SC for both branch matrices. | SC. | Two copies of the exact bounds. |
| (57) | `B57`: branchwise integrable/critical/subcritical normalizer limits. | ACrit/ASub and the integrable counterpart, BSC. | Three quantified branchwise limit statements. |

The TV claims printed after (53), (54), and (58) are downstream of the listed
vertices.  Scheffe may only be applied after the prelimit and limit densities
are separately proven to have mass one. Pointwise convergence by itself is
not a TV proof.

## Falsification and stop conditions for GP-Fibre

The GP-Fibre statement must be rejected or narrowed if any of these executable
regressions fails:

1. **Scalar regression.** At `d=1`, `A=[1]`, its right side must simplify to
   `(1+s)^(-1/2)`, and at `s=(a/epsilon)^2` it must equal L4 exactly.
2. **Zero-matrix regression.** At `A=0`, the integral is one. Any proof path
   requiring `A.det != 0` for the general theorem is too narrow and must
   expose the restriction in its public statement rather than claiming the
   general formula.
3. **Diagonal regression.** For `A=diag(b_1,...,b_d)`, the result must be
   `product_i (1+s*b_i^2)^(-1/2)`. This cross-check is where existing L5 can
   be used; it cannot prove the non-diagonal theorem by itself.
4. **Shear regression.** For an invertible non-diagonal shear such as
   `[[1,1],[0,1]]`, a diagonal-only implementation is invalid. Numerically
   and symbolically its determinant is `det(I+s A^T A)`, not
   `product_i(1+s A_ii^2)`.
5. **Determinant-direction regression.** After DF with `A=c I_d`, (49) must
   have leading factor `c^(-d)`. A factor `c^d`, a second `c^(-d)`, or a
   missing factor falsifies the reduction.
6. **Prior omission regression.** Sending the Gaussian-prior factor to one
   must recover the L2/L3 Lebesgue scaling, which is different from GP-Fibre.
   Equality of those two integrals at finite `epsilon` is false in general.

If GP-Fibre is completed only for a diagonal matrix, record it as
`narrowed` and make `SC`, R49, and B55 depend on a still-open non-diagonal
bridge. If it fails for the scalar regression, mark the implementation
`failed`; do not use it to support (49)--(57). If it passes, the project has
only discharged the first common analytic bridge: R49, SC, all asymptotics,
coordinate COVs, and TV remain independently unproved until their own
compiled statements and replay records exist.

## Reproduction baseline

Before registering any descendant, rerun the specific new Lean target and:

```sh
lake env lean Research/NoiseSelectedRectification/<new-module>.lean
lake env lean scripts/NSRTrustedBoundary.lean
python3 scripts/NSRAuditCoverage.py --output todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260915.json
git diff --check
```

A passing trusted-boundary replay proves only the declarations reached by the
import closure. It does not certify an equation whose required vertex remains
absent from that closure.
