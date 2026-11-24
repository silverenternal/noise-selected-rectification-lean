# N3 pure finite-noise head to BL-tail obstruction (2026-09-26)

## Scope

Second-stage N3 only.  This audit checks whether the existing
`N1PureDimensionalFiniteHeadTail20260925` theorem can directly discharge the
finite-head hypotheses of `P2N3FiniteHeadComplementAssembly20260926`.

## Verified inputs

`exists_finset_uniform_certifiedFiniteNoiseMass_tail_lt` supplies a finite
head whose complement satisfies an `ENNReal` bound on
`certifiedFiniteNoiseMass` uniformly for positive epsilon.  The N3 assembly,
however, requires for every bounded-Lipschitz test a real-valued omitted
observable bound and a separate cemetery bound:

```text
omitted test H epsilon : ℝ
cemetery test epsilon : ℝ
```

## Exact missing bridge

The certified finite-noise mass is a source-side Gaussian-prior integral
bound.  `N3PureDimensionalFiniteHeadBridge20260926` now closes the scalar
`ENNReal`-to-real finite-head conversion and, under an explicit
observable-to-mass domination certificate, the common finite-head omitted
observable bound.  The remaining physical obstruction is that no current
theorem identifies each promoted physical cell with the certified source
cell, transports that bound through the physical chart, or supplies the
independent cemetery estimate.  In particular, the following conversions
remain absent:

1. source `certifiedFiniteNoiseMass` to physical-cell likelihood integral;
2. physical-cell likelihood integral to bounded observable numerator;
3. a physical-cell likelihood bound to the bounded-test numerator certificate
   for the actual allocation;
4. cemetery containment and its independent vanishing estimate.

The existing `Spec` omitted-tail caller likewise keeps physical subcell
containment and the observable-to-tail inequality explicit; those hypotheses
cannot be inferred from `Spec` or from the source finite-noise mass alone.

The new `N2GqBudgetUniformTailCaller20260926` composition now supplies the
common normalized physical tail once its explicit physical domination and
measurability certificates are provided.  It narrows the N3 gap to the actual
physical certificate, observable-to-tail inequality, and cemetery estimate; it
does not remove any of those caller obligations.

## Disposition

This route is `blocked`, not failed: the finite-head source estimate remains
valid and reusable once a physical chart/image transport and bounded-test
majorant are proved.  No N3 BL convergence claim is promoted.

## Reproduction

```text
lake env lean Research/NoiseSelectedRectification/N1PureDimensionalFiniteHeadTail20260925.lean
lake env lean Research/NoiseSelectedRectification/P2N3FiniteHeadComplementAssembly20260926.lean
```

Both files compile within the trusted boundary; the obstruction is an absent
hypothesis bridge, not a Lean compilation failure.
