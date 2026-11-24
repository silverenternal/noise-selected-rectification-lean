# R7 physical-posterior / coordinate-tail TV bridge audit (2026-09-23)

## Disposition

`R7PhysicalPosteriorCoordinateTVBridge20260923.lean` is a focused, kernel-checked *interface atom*. It closes the purely algebraic last step from an **exact physical-coordinate L¹ transport identity** to the conditional R7 scalar endpoint. It does not establish that identity for the active R7 model. The R7 physical-posterior TV endpoint is therefore still **blocked at the measure-transport premise**, not proved.

## Checked conclusion

For real physical densities `p_n, q_n` over a specified measure `mu`, write

```text
physicalDensityTV(mu,p_n,q_n) = (1/2) ∫ |p_n(x) - q_n(x)| dmu(x).
```

The new theorem proves, for every `n`,

```text
normalizer_n ≥ 1
∧ ∫ |p_n-q_n| dmu = 2 * postRootTailMass(n,T) / normalizer_n
∧ postRootTailMass(n,T) ≥ 0
─────────────────────────────────────────────────────────────────
physicalDensityTV(mu,p_n,q_n) ≤ postRootTailMass(n,T).
```

Together with the already checked selected-root decay `postRootTailMass(n,T) → 0`, it proves `physicalDensityTV(mu,p_n,q_n) → 0` under those stated premises.

The focused command, run from the Lake root, exited `0`:

```sh
lake env lean Research/NoiseSelectedRectification/R7PhysicalPosteriorCoordinateTVBridge20260923.lean
```

Both printed theorem axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.

## The exact unproved premise

For the active R7 family, the missing theorem must instantiate all symbols in one statement and prove the following equality:

```text
∫_physical |posterior_n(x) - candidate_n(x)| dx
  = 2 / Z_n * ∫_{t > T_n} criticalActualIntegrand(n,t) dt.
```

It must additionally prove that `posterior_n` and `candidate_n` are the claimed probability densities, identify `Z_n` as their physical normalizer, and establish the required lower bound `Z_n ≥ 1` (or an eventual version, which is enough for convergence). If `candidate_n` is the normalized head restriction, its renormalization factor must appear in this identity; if it is the unnormalized head restriction, it is not a probability law and calling the half-L¹ quantity TV would be invalid.

The equality requires all of the following measure-level facts:

1. a measurable physical-to-`t` coordinate map on the stated support;
2. its Jacobian or Radon--Nikodym formula for the physical reference measure;
3. a definition of the candidate law in the same physical coordinate;
4. an exact head/tail partition up to null sets; and
5. equality of the transported physical kernel with `criticalActualIntegrand`, including the normalizer scale.

Existing R7 files establish scalar phase, normalizer, and post-root integral facts. They do not define an R7 physical posterior/candidate pair and do not supply this pushforward/Radon--Nikodym identity.

## Why no automatic bridge exists

A scalar tail limit alone cannot imply a physical TV bound. At the abstract types used by the Lean atom take a one-point physical space, `p = 0`, `q = 1`, `normalizer = 1`, and a scalar tail equal to zero. Then `physicalDensityTV = 1/2` while the scalar tail is zero. Thus neither nonnegativity nor normalizer positivity can replace `hcoordinate_l1`.

Likewise, equality of coordinate *sets* does not entail equality of their measures under a nonlinear map: the Jacobian/Radon--Nikodym factor can change the integral. This is the same category of obstruction documented for the G2-2 ENNReal pullback bridge. No current scalar R7 theorem removes it.

## Registration status

An independent semantic review confirmed that `physicalDensityTV` is only the
half-`L¹` density expression until the caller establishes probability-law
status, and that the transport equality remains an explicit premise. The
focused atom is now registered in `FlowAArchitectureProofs` and
`scripts/NSRTrustedBoundary.lean`. It is cited only as
`conditional / blocked at physical measure transport`; it is not an
unconditional R7 posterior theorem.
