# Frequency-Amplitude Trichotomy: Result and Stop Decision

## Exact family

Fix normalized Haar measure `dm = dz/(2*pi)` on the circle and let

```text
theta_(epsilon,n)(z) = epsilon sin(nz),
gamma_(epsilon,n)(z) = (cos theta_(epsilon,n)(z), sin theta_(epsilon,n)(z)).
```

This is a zero-winding real lift. Direct differentiation gives

```text
theta'_(epsilon,n)(z) = epsilon n cos(nz),
Wr(gamma,gamma')(z) = epsilon n cos(nz).
```

Consequently, for `n >= 1`,

```text
sup |Wr|^2 = (epsilon n)^2,
integral |Wr|^2 dm = (epsilon n)^2 / 2,
|gamma(z) - (1,0)|^2 = 2(1-cos(theta(z))) <= 2 epsilon^2.
```

At the wavelength `r_n=1/n`, the dimensionless derivative defect is exactly
`r_n^2 sup|Wr|^2=epsilon^2`. Thus coefficient amplitude, fixed-scale Levi
energy, and wavelength-normalized Levi defect are distinct quantities.
`QFUSFrequencyAmplitude.lean` proves the derivative and Wronskian identities,
the exact pointwise correction formula, the attained supremum, the wavelength
normalization, and the finite-parameter regime separation.

## Sharp three-regime witness

Write `m=k+1`, so no zero-frequency exception is hidden.

| Regime | amplitude | frequency | correction scale | Levi amplitude squared |
|---|---:|---:|---:|---:|
| subcritical | `m^-2` | `m` | `m^-4` | `m^-2 -> 0` |
| critical | `m^-1` | `m` | `m^-2 -> 0` | `1` |
| supercritical | `m^-1` | `m^2` | `m^-2 -> 0` | `m^2 -> infinity` |

All three coefficient curves converge uniformly to `(1,0)`, but their Levi
fields respectively converge strongly to zero, remain bounded and purely
oscillatory, or escape every bounded `L2` set. This disproves any rule that
infers a safe freeze from update amplitude alone.

## Candidate defect measure

For a bounded Levi sequence define

```text
nu_k = |Wr_k|^2 dm.
```

In the critical regime `Wr_k(z)=cos(mz)`. The Riemann-Lebesgue mechanism gives

```text
Wr_k weakly converges to 0 in L2,
nu_k weak-* converges to (1/2) dm.
```

This is oscillation, not concentration: its mass remains spatially uniform.
Constant rotations of the coefficient circle preserve `Wr` exactly;
translations of `z` alter microscopic phase but not the limiting Haar measure.
The supercritical family has unbounded total mass, so it has no finite Radon
defect-measure subsequence without an extra normalization.

## Prior-identity verdict

The critical limit is a textbook Fourier instance of the microlocal-defect
mechanism formalized for bounded weakly convergent sequences by
[Gerard, *Microlocal defect measures* (1991)](https://doi.org/10.1080/03605309108820822).
Derivative-sensitive Hodge/least-squares control for one-dimensional
codistributions was already developed by
[Banaszuk, Swiech and Hauser (1996)](https://doi.org/10.1007/BF02551328).
The new Lean content is therefore an exact project calibration, not a new
compactness invariant.

The N0 stop condition is met: after fixing phase and winding, this one-mode
family reduces to standard Fourier/Hodge and microlocal-defect theory. N1 is
not opened. A pure-mathematics revival requires a genuinely intrinsic
higher-codimension interaction measure that survives frame changes and is not
determined by ordinary Fourier energy.

## Project consequence

For Flow-oE freezing, log four quantities separately:

1. update amplitude;
2. clock/frequency scale;
3. frequency-weighted commutator or Levi proxy;
4. accumulated phase/cycle drift.

The critical witness shows why a vanishing write amplitude can coexist with a
nonvanishing commutator budget. This is a falsifiable diagnostic prescription;
it is not evidence that the learned channel dynamics form a foliation.
