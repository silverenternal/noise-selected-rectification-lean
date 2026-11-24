# R7 quartic local-model / active-manuscript bridge audit — 2026-09-15

## Verdict

**No explicit family in the active manuscript is the Lean quartic family**

\[
 u\longmapsto \exp\{-b u^2-c\varepsilon_n^2u^4\},
 \qquad b>0,\ c\geq0,\quad \varepsilon_n=(n+1)^{-1}.
\]

The completed Lean theorem is therefore a verified local normal-coordinate
calibration only. It cannot be cited as a proof of any theorem in
`manuscript/r2_beta_phase/log_tail_main.tex`, including the fixed-codimension,
fixed-matrix, or branch-matrix extensions. This is a mismatch finding, not a
claim that a quartic reduction is impossible under new hypotheses.

## Sources inspected

| Source | SHA-256 | Relevant content |
| --- | --- | --- |
| `manuscript/r2_beta_phase/log_tail_main.tex` | `13c5213ac450e88065862dae91e8013bd9059c9ebeaa295e19d7864507885ae0` | Active manuscript imports, at lines 56--68, its exact-family and polynomial-phase extensions. |
| `log_tail_fixed_codimension_polynomial_phase_extension.tex` | `44c61547d3c8fa1277f532729117d1bcb36b472871531af340c6a1cf6804b251` | The name “polynomial phase” refers to the polynomial factor in the *tangential tail*, not a quartic normal phase. |
| `log_tail_fixed_matrix_polynomial_phase_extension.tex` | `0614384ee525518863e5a79069e622e4691c0c2900fc7ed85f2e04a0be57d247` | Fixed-matrix version. |
| `log_tail_branch_fixed_matrix_polynomial_phase_extension.tex` | `6aff3d099e7b7b7d44bb9526284ba437762f5ff36ca348b4e4bb2241b02e6096` | Two branch-matrix version. |
| `R7NonlinearQuarticPhaseSmallNoise.lean` | `1f9faa09ac527184ee44b976b326d7601bbe136cde9b4adfc662f13c530ff813` | Exact scalar local family and unnormalised mass convergence. |
| `R7NonlinearQuarticPhaseSmallNoiseBranches.lean` | `1ecb0a4de969b6e5854f56a6a16a92d00385563b1373c4001e033835a0086795` | Two-branch quotient of those scalar masses. |
| `R7NonlinearQuarticPhaseTV.lean` | `a17e7e6ffb6dabb24b0a42a73e3cb300b9176b7279bf06fd4f423c8517690583` | Fixed scalar normalized-density `L¹` theorem, if its current module is built. |

## Exact comparison

### Lean side

`scaledQuarticPhaseDensity` is defined in
`R7NonlinearQuarticPhaseSmallNoise.lean:25--30` by

\[
 \exp\{-\bigl(bu^2+c\varepsilon_n^2u^4\bigr)\}.
\]

Its integral result requires the fixed sign conditions `b > 0` and `c >= 0`
(lines 68--76). The branch theorem instead normalizes the two scalar masses

\[
 a_s\int_{\mathbb R}\exp\{-b_su^2-c_s\varepsilon_n^2u^4\}\,du
\]

with fixed positive `a_s` (`R7NonlinearQuarticPhaseSmallNoiseBranches.lean:20--30`,
61--72). It has no tangential coordinate, matrix, Gaussian-product prior,
or moving logarithmic cutoff.

### Active manuscript side

The active family starts from a standard Gaussian product prior and the
*linear-in-normal-variable* likelihood map

\[
 F_{d,\beta}(x,y)=e^{-x^2/(2d)}(1+x^2)^\beta y
\]

in `log_tail_fixed_codimension_polynomial_phase_extension.tex:4--17`, or

\[
 F(x,y)=e^{-x^2/(2d)}(1+x^2)^\beta A_{s(x)}y
\]

in the branch extension at lines 10--17. Thus, conditional on a fixed `x`,
the likelihood exponent is exactly quadratic in `y`; it has no `y^4` term.
The fixed-matrix formula remains linear in `y` at lines 9--19.

After the manuscript's stipulated normal-coordinate change
`W=F(X,Y)/epsilon`, the exact joint density is, respectively,

\[
 K_L^{-1}(1+x^2)^{-q}\varphi_d(w)
 \exp\{-e^{S_L(x^2)}|w|^2/2\}
\tag{M1}
\]

(`log_tail_fixed_codimension_polynomial_phase_extension.tex:120--133`) and

\[
 \frac{2a_{s(x)}(1+x^2)^{-q}\varphi_d(w)
 e^{-e^{S_L(x^2)}|A_{s(x)}^{-1}w|^2/2}}
 {a_+K_{+,L}+a_-K_{-,L}}.
\tag{M2}
\]

(`log_tail_branch_fixed_matrix_polynomial_phase_extension.tex:86--105`).
For every fixed tangential coordinate these are Gaussian, hence quadratic,
in `w`. Their coefficients vary through `x`, `L=log(1/epsilon)`, and, for
(M2), a matrix; they are not `b+c epsilon_n^2 w^2`. Integrating the normal
variable yields the determinant factors and soft-cutoff integrals at
fixed-codimension lines 60--69 and branch-matrix lines 54--83, again with no
quartic normal term.

The manuscript's polynomial-tail terminology is made explicit by
`w_q(t)=t^{-1/2}(1+t)^{-q}` at fixed-codimension lines 14--17 and by the
three regimes in lines 20--57. It does not describe a quartic Taylor term.

## Consequences

1. Setting `c=0` in the Lean statement recovers a scalar Gaussian integral,
   but removes the claimed quartic correction and makes the Lean density
   independent of `n`. It does **not** bridge the manuscript's tangential
   mixture, normal-coordinate transformation, or logarithmic cutoff.
2. A formal local Taylor expansion of some *new* nonlinear likelihood would
   also be insufficient: this Lean theorem needs an **exact** density
   reduction (or separately formalized remainder bounds and a transfer
   theorem), and the manuscript families above are already exactly quadratic
   in their normal variables.
3. The currently kernel-checked quartic result may be described only as a
   one-dimensional fixed local model. The narrower fixed affine/matrix
   calibration is separately documented in
   `todo/R7_AFFINE_BRANCH_MATRIX_MANUSCRIPT_BRIDGE_AUDIT_20260915.md`; it
   does not supply a quartic bridge.

## Retirement condition and admissible revival

Treat the proposed claim **“the present quartic Lean theorem proves an active
R7 manuscript family” as retired** unless all of the following are added and
verified:

1. an explicit manuscript or new-model family with a named normal coordinate
   `u`, a noise schedule related to `epsilon_n`, and an exact identity or
   quantified reduction to
   `exp (-(b*u^2 + c*epsilon_n^2*u^4))` with `b>0`, `c>=0`;
2. a proof that the prior/Jacobian and all other coordinates produce the Lean
   Lebesgue branch mass (or an explicit weighted generalization), uniformly
   over the region used in the posterior;
3. a proof that the resulting branch prefactors, cutoffs, and normalizers are
   exactly those in the scalar two-branch quotient; and
4. a new independent audit and build of the resulting bridge module.

Without all four items, labels such as `manuscript-proved`, `R7 theorem`,
`posterior TV`, or a determinant-only sign law are unsupported by the
quartic chain.

## Reproduction commands

Run from the repository root:

```sh
nl -ba manuscript/r2_beta_phase/log_tail_main.tex | sed -n '39,68p;194,208p'
nl -ba manuscript/r2_beta_phase/log_tail_fixed_codimension_polynomial_phase_extension.tex | sed -n '4,17p;60,69p;120,133p'
nl -ba manuscript/r2_beta_phase/log_tail_branch_fixed_matrix_polynomial_phase_extension.tex | sed -n '10,17p;54,105p'
nl -ba R7NonlinearQuarticPhaseSmallNoise.lean | sed -n '25,30p;68,76p'
nl -ba R7NonlinearQuarticPhaseSmallNoiseBranches.lean | sed -n '20,30p;61,72p'
sha256sum manuscript/r2_beta_phase/log_tail_main.tex \
  manuscript/r2_beta_phase/log_tail_{fixed_codimension_polynomial_phase_extension,fixed_matrix_polynomial_phase_extension,branch_fixed_matrix_polynomial_phase_extension}.tex \
  R7NonlinearQuarticPhase{SmallNoise,SmallNoiseBranches,TV}.lean
```
