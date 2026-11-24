# G3 fixed-refresh local Lipschitz atom audit (2026-09-12)

`RadialTwistPosteriorFixedRefreshLocalLipschitz.lean` supplies a separately
checkable preterminal atom for the genuine posterior quotient.  For
`0 < c ≤ 1`, `0 ≤ t < 1`, it proves a Lipschitz certificate on every unit
observation ball, hence `LocallyLipschitz` and a.e. Fréchet differentiability
there (both Lebesgue and the restricted standard Gaussian measure).

Focused command (exit 0):

```text
lake env lean Research/NoiseSelectedRectification/RadialTwistPosteriorFixedRefreshLocalLipschitz.lean \
  -o /tmp/RadialTwistPosteriorFixedRefreshLocalLipschitz.olean
```

The five printed declarations use only `propext`, `Classical.choice`, and
`Quot.sound`; no `sorryAx` occurs.

This atom is local in the observation variable and fixes positive refresh and
preterminal time.  It does not provide a global Gaussian Sobolev derivative,
divergence/source identity, compression estimate, zero-refresh limit, or an
RLF/PDE theorem.  Therefore G3-1 and G3-2 remain blocked.
