# R7 P1 physical-COV reconciliation — 2026-09-23

**Status:** active, partially passed.  This reconciliation uses the registered
Lean sources and the latest full replay record as the authority.  It replaces
the obsolete next-step sentence in the P1 row that still described the
already-completed literal fibre and two-dimensional normal COV as future work.

## Verified chain

The following are kernel-checked, registered facts.

1. `R7ScalarPhysicalPosteriorObjects20260923` defines the literal product-
   Lebesgue raw law and normalized physical density, proves its finite mass,
   Fubini normalizer identity, strictly positive normalizer, density integral
   one, and nullity of the `x = 0` fibre.
2. `R7FiniteTaggedSquareMap20260923` proves the **unweighted**, two-sign,
   finite `Icc a b` square/sign transport.  `R7FiniteWeightedTaggedSquareTransport20260923`
   transports square-coordinate weights on those finite branches only.
3. `R7LiteralWeightedNormalFibreFinite20260923` proves the literal,
   Gaussian-likelihood fibre `Measure.map` formula under the positive normal
   rescaling, with its finite mass obligations discharged.
4. `R7LiteralKernelMeasurability20260923`
   `map_r7Literal_skew_bind_eq_bind_unconditional` proves, for every measure
   `μ` and measurable normal window `J`, the actual two-dimensional equality

   ```lean
   Measure.map (fun (x,y) => (x, a_beta(x) * y / exp (-L)))
     (μ.bind fun x => map (Prod.mk x) (r7LiteralSource L beta J x))
   = μ.bind fun x => map (Prod.mk x) (r7LiteralTarget L beta J x)
   ```

   There are no remaining measure-valued kernel-measurability hypotheses.
   The proof realizes both families as s-finite `Kernel.withDensity` kernels
   and builds their tagged versions with `compProd`, a deterministic base copy,
   and swap.
5. The same file proves the coefficient and both source/target window-density
   representations are even under `x ↦ -x`:
   `scalarPolynomialPhaseCoefficient_neg`, `r7SourceDensity_neg2`, and
   `r7TargetDensity_neg`.  This is a bridge fact, not a completed square-map
   composition.
6. `R7PhysicalSourceBindBridge20260923` closes R7-COV-1: it identifies the
   base-Gaussian source bind with `scalarPhysicalRawMeasure` restricted to the
   Borel normal-window preimage, and hence maps that literal raw restriction
   to the target bind under the normal skew map.
7. `R7TargetBindDensityBridge20260923` expresses the target bind as a joint
   density against `volume.prod volume`, with exact `(x^2,u)` factorization.
   `R7FiniteJointWeightedTaggedSquareTransport20260923` separately proves the
   finite positive/negative product transport for every jointly measurable
   `w (x^2,u)`.  The latter is reusable infrastructure; its concrete R7
   instantiation and branch reassembly have not yet been proved.

The latest complete registered-tree replay for this chain reports
`FlowAArchitectureProofs` passing 9,687 jobs; trusted boundary 13,497
declarations; coverage 531 cited / 1,037 local / 0 missing / 0 uncovered;
snapshot SHA-256
`b66d70186dff8556c91d061dae6e0c4bfe2f16a55f8f90f6c9a9a09ddd14d61c`.

## Exact unproved edges

The theorem above is deliberately polymorphic in `μ`.  It does **not** identify
its source bind measure with any restriction of `scalarPhysicalRawMeasure` or
`scalarPhysicalPosteriorMeasure`.  It also preserves `x`, whereas the final
physical coordinate uses `x²` and `sign x`.

The outstanding work is therefore substantive composition, not a missing
measurability side condition:

| Order | Atomic deliverable | Finite falsification / stopping rule |
| --- | --- | --- |
| R7-COV-1 | **Passed.** Identify the literal physical raw normal-window restriction with the named source bind and compose the normal skew COV. | The theorem remains restricted to Borel `J`; it does not reassemble normal windows. |
| R7-COV-2 | **Passed.** Express the target bind as a jointly measurable density factoring through `(x²,u)`. | This density identity has no square/sign pushforward conclusion. |
| R7-COV-3 | **Passed as generic infrastructure.** Prove finite positive/negative product transport for measurable `w (x²,u)`. | The actual R7 density must still be instantiated on compatible finite branches. |
| R7-COV-4 | **Passed for the explicit finite three-piece window.** Reassemble positive/negative branches and the null zero fibre after literal physical raw normal-skew transport. | The theorem retains Borel `J`, `0 < a ≤ b`, and the precise three-piece restriction; it is not a full-window law. |
| R7-COV-5 | **Finite normalized branch transport and raw tagged-annulus mass exhaustion passed.** The posterior finite branch is the normalizer-scaled raw identity; tagged branch masses exhaust the finite-window raw target mass. A full normalized tagged measure-law and normal-window limit remain open. | No total-variation claim follows from mass convergence alone. |

## Prohibited upgrades

The verified material does **not** prove any of the following:

- a pushforward identity for `scalarPhysicalRawMeasure` or
  `scalarPhysicalPosteriorMeasure` under `scalarPhysicalCoordinate`;
- a full unbounded sign/square/normal coordinate law or branch reassembly;
- convergence in total variation, a rate, or a comparison with a limiting law;
- novelty/priority, journal rank, independent analytic validation, or
  submission readiness.

Thus the correct P1 state is **finite physical raw three-piece COV passed;
full physical coordinate identification and normalization open**, not
`priority_verified` and not a posterior/TV closure.

## Next executable action

Start the remaining **R7-COV-5** coordinate-normalization bridge: divide an
already certified finite raw branch identity by the strictly positive checked
physical normalizer, while retaining the exact finite restriction and tagged
target base. Then prove any target-side exhaustion separately; no TV upgrade
is licensed by raw mass exhaustion alone.

## 2026-09-23 closure update — full posterior tagged-coordinate bridge

The previous paragraph describing a full physical coordinate identification as
open is superseded for the **named composed tagged coordinate map**. Registered
`R7FullPosteriorCoordinateBridge20260923` proves exactly

```text
map squareSignJointMap (map r7NormalSkewMap scalarPhysicalPosteriorMeasure)
= r7NormalizedFullTaggedTargetMeasure,
```

and the right side has total mass one. Registered
`R7NormalizedDiagonalTaggedSetwise20260923` proves its normalized diagonal
restriction family converges on every Borel tagged event, with mass tending to
one. Registered `R7DiagonalTaggedUniformVariation20260923` additionally
proves domination by the full raw tagged target and a uniform Borel-event
error bounded by missing mass, which tends to zero.

This closes the exact tagged-coordinate COV/exhaustion chain. It does not
supply the separate `physicalDensityTV` API theorem: that statement still
requires the explicitly named common physical reference measure and its real
`L¹` density/map transport.
