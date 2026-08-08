# Restricted Gaussian Core Pushforward

## Exact result

`RadialTwistCorePushforward.lean` closes the restricted Radon–Nikodym atom
left open by the posterior-denominator gate. Under the quantitative core
assumptions `κ ≠ 0`, `4 |κ| ≤ α`, `α < 1/18`, and `t ∈ [0,1]`, let

```text
Fₜ(x) = (1-t)x + t Tκ(x),   C = radialCore(κ, α).
```

The formal theorem proves

```text
(Fₜ)♯(γ₂ | C)
  = (Lebesgue | Fₜ(C)).withDensity qcore,

qcore(y) = ρ₂(Fₜ,C⁻¹(y)) / |det DFₜ(Fₜ,C⁻¹(y))|.
```

This is a measure equality, not merely a pointwise mnemonic. Its proof first
establishes that `Fₜ(C)` is measurable and that the chosen inverse is
Lipschitz, continuous, and a.e. measurable on that exact image. It then uses
Mathlib's determinant-weighted change-of-variables theorem and cancels the
strictly positive Jacobian. The source law is unfolded as
`volume.withDensity standardGaussianDensity`; the proof does not infer the
Gaussian identity from a Lebesgue formula without passing through
`withDensity` and `Measure.map`.

## Scope and remaining gate

The formula describes only the source mass initially inside `C`. It does not
claim

```text
(Fₜ)♯γ₂ | Fₜ(C) = qcore · Lebesgue.
```

Indeed, points in `Cᶜ` may also map into `Fₜ(C)`. The full image-side measure
therefore decomposes into the proved core contribution plus a nonnegative
outside-core contribution; no theorem here sets the latter to zero.

`RadialTwistFullPushforwardDecomposition.lean` now formalizes the exact
full-measure split and the resulting positive-kernel lower bound. The
`RadialTwistCoreOverlap.lean` proves more strongly that the outside term
charges the exact core image with positive mass at midpoint, so a one-branch
density formula is structurally false. `PlanarMehlerKernel.lean` supplies a
concrete positive-kernel template, while `RadialTwistOUContractedMap.lean`
shows that the positive-noise centre is `G_(c,t)`, not `F_t`. The remaining
LC2 gate is to transfer the core/multibranch estimates to that contracted map
and control the relevant Gaussian convolution and numerator quotient
uniformly. Null-caustic or Gaussian-tail statements alone do not close it.
