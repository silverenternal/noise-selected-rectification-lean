# R7 physical escape probability certificates — 02/04/05 evidence

## 02. Lean artifact

`R7PhysicalEscapeProbabilityCertificates20260924.lean` proves:

- generic relative-reference density certificate
  `ReferenceProbabilityDensityCertificate`;
- `toReal_probabilityDensityCertificate_of_withDensity`;
- `realDensityMeasure_isProbabilityMeasure_of_certificate`;
- ENNReal measure certificates
  `fullEscapeWithDensity_isProbabilityMeasure` and
  `selectedEscapeWithDensity_isProbabilityMeasure`;
- exact real-density certificates
  `fullEscapeRealDensityCertificate` and
  `selectedEscapeRealDensityCertificate`;
- exact real-density measure certificates
  `fullEscapeRealDensityMeasure_isProbabilityMeasure` and
  `selectedEscapeRealDensityMeasure_isProbabilityMeasure`;
- simultaneous pair interfaces
  `escapeRealDensity_probabilityCertificates` and
  `escapeRealDensityMeasures_areProbability`.

## 04. Boundary disposition

Status: **passed at focused-source scope**.  This closes the probability-law
precondition for the two literal real escape densities. The later
`R7ConventionalEscapeSetwiseTV20260924` closes the independent
event-supremum bridge. No global registry was modified during the delegated
proof pass; the integration replay below records the later registration.

## 05. Focused replay

Command:

```sh
lake env lean \
  Research/NoiseSelectedRectification/\
R7PhysicalEscapeProbabilityCertificates20260924.lean
```

Result: passed.  All ten printed declarations depend only on `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` appears.

## 05 integration replay

Registered target builds and the full trusted-boundary replay passed. The
consolidated replay checked 15,128 `VPSP` declarations; coverage was 565 cited
/ 1,261 closure sources / 0 missing / 0 uncovered, and `git diff --check`
passed.
