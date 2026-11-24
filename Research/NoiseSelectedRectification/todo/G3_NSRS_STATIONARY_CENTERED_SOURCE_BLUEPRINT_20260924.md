# G3 stationary NSR-S centered-source gate — blueprint (2026-09-24)

## Atomic target

Audit whether the literal NSR-S objects can instantiate the direct `L¹`
producer required by `P3NoiseUniformL1CenteredEnergySourceLimit20260924`.

The required nontrivial inputs are a time-indexed energy `E : ℝ → X → ℝ`,
its temporal derivative `E'`, and a small-noise filter for an `L¹` comparison
of the resulting `centeredEnergySource` with a named limit.

## Input audit / failure gate

The literal `NSRSFibreSkeleton` exposes `forward`, `target`, `residual`, and
its static residual energy. The checked NSR-S posterior files use
`residualEnergy data` and `residualGaussianLikelihood data ε`; they provide
no `t ↦ E t`, no `E'`, and no temporal `HasDerivAt` field. A nonstationary
source and its proposed `L¹` limit therefore cannot currently be stated from
the project NSR-S interface.

## Smallest executable calibration

Embed `residualEnergy data` as the constant family
`E(t,x) = residualEnergy data x`, set `E'(t,x)=0`, and prove:

1. the concrete centered source is pointwise zero;
2. it is integrable for every reference measure;
3. its direct `L¹` error to zero tends to zero along every noise filter.

## Semantic gate

This is a stationary calibration only. It supplies neither a nonzero
finite-noise derivative, evidence convergence, a nontrivial source limit,
PDE identification, nor a G4 conclusion. The absence of the temporal
NSR-S energy interface remains the precise blocker for a nontrivial G3
producer.
