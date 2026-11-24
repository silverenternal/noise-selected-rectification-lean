# N1 affine live scalar-normalizer middleware blueprint (2026-09-24)

## Literal objects

Fix one `AffineAlignedFirstNormalTubeCell P`, its anchored centre, its physical
cell `P.cell`, ambient Lebesgue measure, one compatible prior, and one noise
value.  Compare only

```text
E(z) = affineExplicitFibrewisePhysicalWeight
         (affineAnchoredStratumCenter P.R.A 0) z
A(z) = affineAlignedPhysicalWeight P prior epsilon z.
```

The live selected product integral enters only through the existing exact
same-cell inverse-COV equality.  No global explicit chart is identified with
the selected strict-IFT inverse.

## Atomic proof target

1. Prove `E(z)` is strictly positive and finite at every physical point.
2. Define the exact scalar correction

   ```text
   C(z) = A(z) / E(z).
   ```

   Prove `C(z) * E(z) = A(z)` pointwise, without an assumption.
3. Prove that a supplied constant proportionality `A = c E` on `P.cell`
   transports through the same-cell integral and then through the existing
   live selected inverse-COV identity.
4. Prove normalization removes this constant exactly when `c` is nonzero and
   finite.  This isolates the smallest sufficient bridge for equality of the
   normalized cell laws even when the unnormalized masses differ.

## Failure gate

The correction is generally point-dependent.  Its definition and exact
factorization do not prove it is constant.  No unconditional translated-raw / 
aligned-physical / live-selected equality may be claimed until constancy (or
an equivalent same-cell scalar equation) is proved for the literal objects.
