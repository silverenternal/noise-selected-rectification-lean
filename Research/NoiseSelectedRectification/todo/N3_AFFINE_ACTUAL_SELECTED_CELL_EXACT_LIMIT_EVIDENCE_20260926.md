# Actual affine selected-cell exact small-noise limit — 2026-09-26

Status: **proved for every actual promoted affine selected cell**; no global
posterior conclusion is claimed.

The Lean theorem
`N3AffineActualSelectedCellGaussianDCT20260926.tendsto_affine_actualSelectedCell_likelihood_div_epsilon_eq_tangentCharge`
states, for each index `n` of the literal near-level Lindelöf allocation,

\[
\lim_{\epsilon\downarrow0}\epsilon^{-1}
\int_{C_n}\exp\!\left(-\frac{\|F(z)-y\|^2}{2\epsilon^2}\right)
\,d\mu(z)
= \left(\varphi(0)\int_{\mathbb R}e^{-u^2/2}\,du\right)
\int_{\{t:(0,t)\in\Gamma(C_n)\}}\varphi(t)\,dt,
\]

where `C_n` is the **actual selected physical cell**, `μ` is the registered
standard Gaussian prior, `Γ` is the one fixed global affine physical
normal × tangent coordinate, and `φ = gaussianPDFReal 0 1`. The normal
parenthesis is left in exact Lean-integral form; it equals one by standard
Gaussian normalization, but that simplification is unnecessary for the
fixed-cell limit.

Proof ingredients are all same-object:

1. `N2AffineGlobalPhysicalProductDensity20260926` transports the real
   likelihood integral on `C_n` to its exact global-coordinate trace with
   the shared normal × physical-tangent Gaussian density.
2. `N1AffineSourceSphereFinite20260926` proves that the zero-normal frontier
   trace of this **actual** cell image is finite and Lebesgue-null. Its proof
   uses source balls, the finite predecessor union, and the literal priority
   difference.
3. `N3AffineActualSelectedCellIndicatorAE20260926` makes the moving cell
   indicator eventually stable for almost every tangent coordinate.
4. `N3AffineActualSelectedCellGaussianDCT20260926` applies dominated
   convergence under an integrable product of a rescaled normal Gaussian and
   the unchanged tangent Gaussian PDF. Exact normal-only change of variables
   supplies the factor `epsilon⁻¹`; product Fubini gives the displayed
   zero-section coefficient.

Focused verification from repository root:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineSourceSphereFinite20260926.lean
lake env lean Research/NoiseSelectedRectification/N3AffineActualSelectedCellIndicatorAE20260926.lean
lake env lean Research/NoiseSelectedRectification/N3AffineActualSelectedCellGaussianDCT20260926.lean
all exit 0; #print axioms contains only propext, Classical.choice, Quot.sound
```

This is a fixed-cell affine calibration. It does not exchange the small-noise
limit with the infinite selected-cell sum, establish a global denominator
asymptotic, or prove a literal posterior weak limit. Those are separate
countable-tail and normalization obligations.
