# R7 General-Matrix Bridge to Manuscript Equation (50)

Date: 2026-09-16
Module: `Research.NoiseSelectedRectification.R7GeneralMatrixSoftCutoffSpectral`
Source manuscript: `manuscript/r2_beta_phase/log_tail_fixed_matrix_polynomial_phase_extension.tex`

## 1. Manuscript equation (50) — verbatim

From `log_tail_fixed_matrix_polynomial_phase_extension.tex`, lines 42–46:

> For $s\le 0$ and $s\ge 0$, respectively, determinant monotonicity yields
> \[
>   0\le 1-D_A(s)\le\frac{e^s}{2}\operatorname{tr}(C^{-1}),
>   \qquad D_A(s)\le|\det A|e^{-ds/2}.      \tag{50}
> \]

Notation in the manuscript:
- $A\in GL_d(\R)$, $C=A^TA$, $C^{-1}=(A^TA)^{-1}$ is the inverse Gram of $A$.
- $D_A(s)=\det(I_d+e^s C^{-1})^{-1/2}$.
- $\operatorname{tr}(C^{-1})$ is the matrix trace.
- $d$ is the dimension `Fintype.card n` in Lean.

Equation (50) supplies the per-$s$-sign inequalities that, after multiplying
through by the right geometric weight, drive the trichotomy (49)→(52).  Both
inequalities are stated *without* the coordinate-diagonal hypothesis assumed
elsewhere in the manuscript: they apply to the literal fixed (possibly
non-diagonal) matrix $A$.

## 2. Lean declarations that prove (50)

The audited closure of `VPSP.R7GeneralMatrixSoftCutoffSpectral` already lives in
`scripts/NSRTrustedBoundary.lean` (lines 113, 902, 1377–1385) with exit-0
gate status as of 2026-09-16.  Every declaration below has axiom closure
`{propext, Classical.choice, Quot.sound}`.

| Manuscript half of (50) | Lean declaration | File line |
|---|---|---|
| $\det(I_d+e^s C^{-1}) = \prod_i (1+e^s\lambda_i(C^{-1}))$ (spectral channel identity, used to *both* sides) | `VPSP.R7GeneralMatrixSoftCutoffSpectral.det_one_add_smul_eq_prod_spectralChannels` | R7GeneralMatrixSoftCutoffSpectral.lean:32 |
| Equality $D_A(s)=\prod_i (1+e^s\lambda_i)^{-1/2}$ (the operative determinant form) | `VPSP.R7GeneralMatrixSoftCutoffSpectral.matrixSoftCutoff_eq_spectralSoftCutoffProduct` | R7GeneralMatrixSoftCutoffSpectral.lean:61 |
| $0 \le D_A(s)$ | `VPSP.R7GeneralMatrixSoftCutoffSpectral.matrixSoftCutoff_nonneg` | R7GeneralMatrixSoftCutoffSpectral.lean:75 |
| $D_A(s) \le 1$ (with $1-D_A(s)\ge0$) | `VPSP.R7GeneralMatrixSoftCutoffSpectral.matrixSoftCutoff_le_one` | R7GeneralMatrixSoftCutoffSpectral.lean:82 |
| **LHS of (50):** $1-D_A(s) \le \frac{e^s}{2}\sum_i\lambda_i(C^{-1})$ (eigenvalue form) | `VPSP.R7GeneralMatrixSoftCutoffSpectral.one_sub_matrixSoftCutoff_le_exp_mul_sum_eigenvalues` | R7GeneralMatrixSoftCutoffSpectral.lean:91 |
| **LHS of (50):** $1-D_A(s) \le \frac{e^s}{2}\operatorname{tr}(C^{-1})$ (trace form, the literal (50) LHS) | `VPSP.R7GeneralMatrixSoftCutoffSpectral.one_sub_matrixSoftCutoff_le_exp_mul_trace` | R7GeneralMatrixSoftCutoffSpectral.lean:101 |
| **LHS of (50) instantiated on $C^{-1}$:** $1-D_A(s)\le\frac{e^s}{2}\operatorname{tr}((A^TA)^{-1})$ | `VPSP.R7GeneralMatrixSoftCutoffSpectral.one_sub_matrixSoftCutoff_inverseGram_le_exp_mul_trace` | R7GeneralMatrixSoftCutoffSpectral.lean:126 |
| **RHS of (50):** per positive eigenchannel $j$, $D_A(s)^2\cdot e^s\lambda_j(C^{-1})\le 1$ | `VPSP.R7GeneralMatrixSoftCutoffSpectral.matrixSoftCutoff_sq_mul_exp_mul_eigenvalue_le_one_of_posDef` | R7GeneralMatrixSoftCutoffSpectral.lean:185 |
| **RHS of (50):** product form $D_A(s)^2\cdot e^{ds}\det M\le 1$ on any PosDef $M$ | `VPSP.R7GeneralMatrixSoftCutoffSpectral.matrixSoftCutoff_sq_mul_exp_card_mul_det_le_one` | R7GeneralMatrixSoftCutoffSpectral.lean:146 |
| **RHS of (50) instantiated on $C^{-1}$:** $D_A(s)^2\cdot e^{ds}\det C^{-1}\le 1$ | `VPSP.R7GeneralMatrixSoftCutoffSpectral.matrixSoftCutoff_inverseGram_sq_mul_exp_card_mul_det_le_one` | R7GeneralMatrixSoftCutoffSpectral.lean:176 |
| Supporting: $C^{-1}$ is `PosDef` whenever $A.\det\ne 0$ (no diagonal hypothesis) | `VPSP.R7GeneralMatrixSoftCutoffSpectral.inverseGram_posDef` | R7GeneralMatrixSoftCutoffSpectral.lean:113 |

## 3. Bridge between manuscript symbol and Lean declaration

- $D_A(s)$ in the manuscript is exactly
  `matrixSoftCutoff s (inverseGram A)` in Lean, because `inverseGram A =
  (A.transpose * A)⁻¹ = (AᵀA)⁻¹ = C⁻¹`, so
  `matrixSoftCutoff s C⁻¹ = det(I+e^s C⁻¹)^(-1/2)`.
- $\operatorname{tr}(C^{-1})$ in the manuscript is `(inverseGram A).trace`.
- $|\det A|$ in the manuscript RHS of (50) is `|A.det|`.  In Lean the bound
  $D_A(s)^2\cdot e^{ds}\det C^{-1}\le 1$ is equivalent to
  $D_A(s)\le (\det C^{-1})^{-1/2} e^{-ds/2} = |\det A|\,e^{-ds/2}$ by the
  determinant identity $\det C^{-1} = \det (A^TA)^{-1} = (\det A)^{-2}$.
  The spectral module records the determinant-product form.  The separately
  registered `R7MatrixPhaseManuscriptBridge` supplies the displayed
  determinant conversion and the literal $|\det A|\,e^{-ds/2}$ inequality;
  its focused replay is recorded below in section 4.

## 4. Bridge-status items (not blocking this task)

- **B1 (closed by an existing named bridge; reconciled 2026-09-21).**
  `VPSP.R7MatrixPhaseManuscriptBridge.det_inverseGram_eq_inv_sq_det` and
  `VPSP.R7MatrixPhaseManuscriptBridge.inv_sqrt_det_inverseGram_eq_abs_det`
  supply the determinant conversion.  Its
  `equation50_positive_side_at_phase` then proves the literal
  $D_A(s)\le |\det A|\,e^{-ds/2}$ statement at the named manuscript phase
  (under the displayed nonnegative-phase hypothesis).  Thus this is not a
  deferred Mathlib or algebra blocker.  It remains only a pointwise
  fixed-invertible-matrix bridge and does not promote the parent R7 gate.
- **B2.** The sign-split `$s\le 0$ vs $s\ge 0$` shown in the manuscript is
  not asserted as a hypothesis in the Lean theorems above.  The Lean
  inequalities hold for *all* real $s$, so the sign split is a *use* of the
  Lean inequalities, not a hypothesis of them.  This matches the manuscript's
  phrasing "for $s\le 0$ and $s\ge 0$, respectively, determinant monotonicity
  yields", which only deploys the inequalities on those two sign regimes.

## 5. Status snapshot

- `lake env lean R7GeneralMatrixSoftCutoffSpectral.lean` — exit 0
- `lake env lean R7MatrixPhaseManuscriptBridge.lean` — exit 0 (focused replay, 2026-09-21)
- The listed spectral declarations and the three manuscript-bridge declarations
  have axiom closure `{propext, Classical.choice, Quot.sound}`; none has `sorryAx`.
- Module already listed in `scripts/NSRTrustedBoundary.lean` (imports line 113,
  `requiredModule` line 902, all six `requiredName` entries at lines
  1377–1385); no edit to that file is required for this task.
- `bash scripts/check_nsr_trusted_boundary.sh` — see companion report.