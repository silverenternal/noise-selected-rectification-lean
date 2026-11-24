# N1 affine translated-raw/live-selected bridge blueprint (2026-09-24)

## Objects under comparison

At the exact aligned anchored centre

```text
qP = affineAnchoredStratumCenter P.R.A 0,
```

the explicit physical weight is

```text
affineExplicitFibrewisePhysicalWeight qP z
  = affineExplicitRawDensity (z - qP).
```

The aligned physical inverse-COV theorem instead starts from

```text
affineAlignedPhysicalWeight P prior epsilon z
```

on `P.cell`, and transports it to

```text
frozenHaarPulledProductDensity e
  (affineAlignedLiveInverseCOVDensity P prior epsilon)
```

on the canonical selected product cell.  The latter contains the derivative
determinant of the selected local inverse, the prior normalizing constant,
and the residual likelihood.

## Audit target

1. Name the live selected product density and its exact product domain.
2. Record the exact pointwise physical equality still required:

   ```text
   affineExplicitRawDensity (z - qP)
     = ofReal ((priorConstant * gaussianWeight z) * likelihood epsilon z).
   ```

3. Given the already proved selected inverse-COV mass identity, prove that
   explicit mass equals live selected product mass if and only if explicit
   mass equals aligned physical numerator mass on the same `P.cell`.
4. Prove that pointwise equality on `P.cell` supplies this integral bridge.

## Failure gate

Do not identify the global explicit inverse with the strict-IFT selected
inverse.  Do not erase the selected inverse determinant or global Haar
factor.  Do not call the unnormalized live inverse-COV density a normalized
posterior density: normalization additionally requires division by the actual
evidence.
