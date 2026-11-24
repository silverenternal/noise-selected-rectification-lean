# N1 affine selected-subset COV producer evidence (2026-09-24)

Artifact:
`Research/NoiseSelectedRectification/N1AffineSelectedSubsetCOVProducer20260924.lean`

Static endpoint:
`lintegral_affineAlignedPhysicalSubset_eq_liveSelected_inter`.

The endpoint instantiates the registered generic refined inverse-COV theorem
on every measurable selected preimage subcell, using the exact set and
integrability inheritance middleware.  After a shared-file concurrency merge,
it now obtains both integrability premises from the preserved fully qualified
bundle theorem and obtains coordinate-cell measurability from the appended
exact-intersection middleware.  No Lean process was started.  Status: `merged
static implementation; pending root focused replay; not registered`.

The first root focused replay reached only two unknown-identifier errors for
`residualGaussianLikelihood`.  The producer was then given the same
`P2NSRSCanonicalComplementSuppression` namespace opening used by the verified
inheritance module.  This was a name-resolution-only repair; all statements
and proof terms remain unchanged.

Root focused replay after that repair passed.  The sole printed endpoint
depends exactly on:

```text
propext
Classical.choice
Quot.sound
```

At that checkpoint the status was `focused passed; pending registration and
full replay`; the registered status is recorded below.
## Registered aggregate replay

Registered and replayed in the 10,012-job build.  Status:
`passed_scoped; registered`.
