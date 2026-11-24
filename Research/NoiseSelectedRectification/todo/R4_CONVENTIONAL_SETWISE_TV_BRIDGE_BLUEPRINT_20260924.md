# R4 conventional setwise-TV bridge blueprint — 2026-09-24

## 00. Claim boundary

For two nonnegative measurable integrable Lebesgue densities `p,q` of mass
one, identify

```text
sup { |μ(S) - ν(S)| : S measurable }
```

with `(1/2) ∫ |p-q|`, where `μ = volume.withDensity (ofReal ∘ p)` and
`ν = volume.withDensity (ofReal ∘ q)`.  Then instantiate the result with the
literal raw and selected R4 normalized kernels.  No claim is made for signed
or non-probability inputs.

## 01. Atomic proof route

1. If `∫ f = 0`, split the integral over `S` and `Sᶜ` to prove
   `|∫_S f| ≤ (1/2) ∫ |f|`.
2. For measurable `f`, use `S = {x | 0 ≤ f x}` and Mathlib's positive-part
   identity to prove equality.
3. Package the preceding two statements as an `IsGreatest` theorem and an
   equality for the real `sSup`.
4. Use the checked signed-density difference bridge only to identify each
   positive-measure event difference with `∫_S (p-q)`.
5. Consume the probability-density certificates and the existing R4
   half-`L¹` bound to obtain the literal conventional setwise-TV bound.

## 02. Semantic interfaces

- Event class: all Borel-measurable subsets of `ℝ`.
- Measure value: `Measure.real`, valid here because the density measures are
  finite.
- Convention: `sup_S |μ(S)-ν(S)|`, equal to half `L¹` for probability
  densities.
- Literal R4 maps: the same raw kernel, selected-contact kernel, normalizers,
  `L`, `δ`, `m`, `n`, and `α` as the registered half-`L¹` theorem.

## 03. Required output

`R4ConventionalSetwiseTVBridge20260924.lean` with no `sorry`, custom axiom,
or opaque source.  Registration and global replay are left to the root
integration pass.
