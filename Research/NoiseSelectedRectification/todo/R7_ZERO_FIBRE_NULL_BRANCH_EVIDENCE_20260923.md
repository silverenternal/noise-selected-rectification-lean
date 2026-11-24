# R7 zero-fibre null-branch evidence (2026-09-23)

**Status:** passed, kernel checked.

The registered set

```lean
scalarPhysicalZeroXFibre = { (x,y) | x = 0 }
```

has zero `volume.prod volume` mass by
`volume_prod_scalarPhysicalZeroXFibre`. The proof uses
`Measure.measure_prod_null_of_ae_null`: all sections except the singleton
`x=0` are empty, and that exceptional singleton has real Lebesgue measure
zero. It does not incorrectly require the nonempty `x=0` section itself to
have finite or zero y-volume.

Absolute continuity of `withDensity` then gives both

```lean
scalarPhysicalRawMeasure_zeroXFibre
scalarPhysicalPosteriorMeasure_zeroXFibre.
```

This discharges the zero-branch mass obligation for the future square/sign
COV. It does not prove either nonzero branch's weighted map formula or their
reassembly.
