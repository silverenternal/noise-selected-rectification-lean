# R7 critical log-tail normalizer/TV endpoint audit (2026-09-23)

## Scope and disposition

`R7CriticalLogTailEndpointComposition20260923.lean` is a newly registered
focused Lean module.  It gives the strongest current scalar endpoint that is
supported by the existing checked R7 chain:

```text
((sqrt(2π) exp(n)) Z_phys(n,1/2) - log T_n,
  integral_(T_n,∞) criticalActualIntegrand(n,t) dt)
  → (log 4, 0).
```

Here `T_n` must be nonnegative, at least one, tend to infinity, and solve the
literal selected critical-root equation.  This is a simultaneous convergence
statement for the actual scalar physical-coordinate normalizer and its
post-root unnormalised tail.  It is not an NSR-S theorem, a matrix-field
result, or a publication claim.

The module also proves the following valid conditional implication:

```text
0 ≤ TV_n ≤ postRootTailMass_n  for every n  =>  TV_n → 0.
```

The physical identification that supplies this domination for an R7 posterior
TV distance is **not present** in the checked dependency chain.  Therefore the
TV conclusion remains `conditional`, and no theorem in this module calls the
post-root tail itself a total-variation distance.

## Focused replay

Run from `/home/hugo/codes/noise-selected-rectification-lean` on 2026-09-23:

```sh
lake env lean Research/NoiseSelectedRectification/R7LogTailScalarIntegrableMovingPhase.lean
lake env lean Research/NoiseSelectedRectification/R7CriticalTailDecayAtom.lean
lake env lean Research/NoiseSelectedRectification/R7MovingHeadExactNormalizerLimit20260918.lean
lake env lean Research/NoiseSelectedRectification/R7PhysicalScaledNormalizerLimit20260919.lean
lake env lean Research/NoiseSelectedRectification/R7LogTailSectionBridgeAtom.lean
lake env lean Research/NoiseSelectedRectification/R7LogLogNormalizerAtom.lean
lake env lean Research/NoiseSelectedRectification/R7CriticalLogTailEndpointComposition20260923.lean
```

All seven commands exited `0`.  The new file's three `#print axioms` outputs
contain only `propext`, `Classical.choice`, and `Quot.sound`.  A focused
`sorry`/`sorryAx` search over the new Lean file returned no matches.

## Registration inventory

| Module | `lakefile.lean` | `scripts/NSRTrustedBoundary.lean` | Status |
| --- | --- | --- | --- |
| `R7LogTailScalarIntegrableMovingPhase` | yes | yes | registered |
| `R7CriticalTailDecayAtom` | yes | yes | registered |
| `R7MovingHeadExactNormalizerLimit20260918` | yes | yes | registered |
| `R7PhysicalScaledNormalizerLimit20260919` | yes | yes | registered |
| `R7LogTailSectionBridgeAtom` | yes | yes | registered |
| `R7LogLogNormalizerAtom` | yes | yes | registered |
| `R7CriticalLogTailEndpointComposition20260923` | yes | yes | registered focused evidence |

After an independent semantic review, the module was added to the sole
`FlowAArchitectureProofs` Lake root list and to the trusted-boundary import
list.  A focused replay is recorded below; no whole-project or
trusted-boundary replay was run in this registration step.  Registration does
not remove the explicit missing physical-TV domination hypothesis.

## Semantic review

The normalizer coordinate and its scaling are exact consequences of
`scalarPhysicalIteratedNormalizer_eq_exp_neg_scale_mul_K`; the first component
therefore has the stated scalar physical meaning.  The second component is
only the equation-(49) scalar-coordinate tail integral.  The pair theorem does
not equate those measures or their coordinates.  The TV theorems quantify over
an arbitrary real-valued sequence and require both pointwise nonnegativity and
pointwise domination by that scalar tail; `squeeze_zero'` proves precisely the
conditional convergence.  No premise is hidden in a typeclass or replaced by a
claim about an R7 posterior.

## Remaining mathematical bridge

To make the conditional TV result an R7 endpoint theorem, a later atom must
state and prove, for the precisely defined physical posterior law and its
candidate truncated/limit law, a bound of the form

```text
TV(physicalPosterior_n, candidateLaw_n) ≤ criticalPostRootTailMass(n,T).
```

That atom must also identify the same physical normalizer and coordinate map
as the scalar objects above.  A generic tail estimate, fixed-matrix soft
cutoff result, or set-level escape statement cannot establish this measure
identity by itself.
