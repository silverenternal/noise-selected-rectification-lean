# N1 affine fixed-centre full-cylinder exhaustion blueprint (2026-09-24)

## Literal family

For a fixed physical centre `q`, use the real-radius family

```text
affineExplicitProductChart q ⁻¹' (Icc (-R) R ×ˢ univ).
```

The integrand is always `affineExplicitFibrewisePhysicalWeight q` and the
measure is always ambient `volume`.  No canonical region, slice charge,
frozen density, or unshifted raw density replaces these objects.

## Exhaustion mechanism

The family is monotone in `R`.  At a physical point `z`, any
`R >= |(affineExplicitProductChart q z).1|` places `z` in the cylinder.
Consequently the cylinders form a Mathlib `AECover volume atTop` indexed by
the real radius.

Apply
`AECover.lintegral_tendsto_of_countably_generated` to the measurable literal
physical weight.  This directly yields convergence of the restricted
lintegrals to its full-plane lintegral as `R -> +infinity`.

For compatibility with the registered R7 exhaustion workflow, also specialize
to `R = n : ℕ`.  Prove monotonicity and exact union `⋃ n, cylinder n = univ`,
then apply `tendsto_measure_iUnion_atTop` to
`volume.withDensity (affineExplicitFibrewisePhysicalWeight q)`.  This provides
an independent continuity-from-below formulation of the same raw-mass
exhaustion.

## Finite total mass and tail

The existing global coordinate result proves finite mass of
`affineCoupledDensity` on `R × R`.  Exact measure-preserving COV for
`affineExplicitProductChartInv q` proves

```text
∫⁻ z, affineExplicitFibrewisePhysicalWeight q z ∂volume
  = ∫⁻ p, affineCoupledDensity p.1 p.2 ∂(volume.prod volume).
```

Thus the total physical mass is finite.  On each measurable cylinder,
`setLIntegral_compl` identifies the tail with `total - inside R`.
`ENNReal.tendsto_const_sub_nhds_zero_iff` then turns the exhaustion convergence
into vanishing complementary mass.

This is a qualitative exact tail theorem.  It does not assert an explicit
decay rate in `R`.
