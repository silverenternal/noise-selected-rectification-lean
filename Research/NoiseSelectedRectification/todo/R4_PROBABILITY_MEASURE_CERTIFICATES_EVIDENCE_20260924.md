# R4 probability-measure certificates — 02/04/05 evidence

## 02. Lean artifact

`R4BranchAdaptedProbabilityMeasureCertificates20260924.lean` proves:

- `isProbabilityMeasure_r4DensityMeasure_of_certificate`, the generic bridge
  from a real Lebesgue density certificate to the exact `withDensity`
  probability measure;
- `rawDensityMeasure_isProbabilityMeasure`, instantiated on the normalized
  raw display-(14) expression;
- `selectedDensityMeasure_isProbabilityMeasure`, instantiated on the
  normalized selected-contact display-(14) expression.

The atom therefore discharges item 1 of the conventional setwise-TV target:
both exact positive measures are probability measures under the manuscript's
global prior-nonnegativity premise and the already audited display-(14)
hypotheses.

## 04. Boundary disposition

Status: **passed at focused-source scope**.  The remaining conventional-TV
obligation is the independent equality between half signed variation and the
chosen supremum over measurable events.  No Lake, trusted-boundary, ledger,
or matrix registration was performed in this delegated task.

## 05. Focused replay

Commands:

```sh
lake env lean -o \
  .lake/build/lib/lean/Research/NoiseSelectedRectification/\
R4BranchAdaptedProbabilityDensityCertificates20260924.olean \
  Research/NoiseSelectedRectification/\
R4BranchAdaptedProbabilityDensityCertificates20260924.lean

lake env lean \
  Research/NoiseSelectedRectification/\
R4BranchAdaptedProbabilityMeasureCertificates20260924.lean
```

Result: passed.  Every printed declaration depends only on `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` appears.

## 05 integration replay

Registered target builds and the full trusted-boundary replay passed. The
consolidated replay checked 15,128 `VPSP` declarations; coverage was 565 cited
/ 1,261 closure sources / 0 missing / 0 uncovered, and `git diff --check`
passed.
