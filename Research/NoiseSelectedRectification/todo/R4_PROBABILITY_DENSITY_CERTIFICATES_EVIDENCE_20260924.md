# R4 probability-density certificates — 02/04/05 evidence

## 02. Lean artifact

`R4BranchAdaptedProbabilityDensityCertificates20260924.lean` proves:

- `rawKernel_nonneg`;
- `selectedKernel_nonneg`;
- `rawNormalizer_pos`;
- `selectedNormalizer_pos`;
- `normalizedRawDensity_nonneg`;
- `normalizedSelectedDensity_nonneg`;
- `integral_normalizedRawDensity_eq_one`;
- `integral_normalizedSelectedDensity_eq_one`;
- `rawProbabilityDensityCertificate`;
- `selectedProbabilityDensityCertificate`.

## 04. Boundary disposition

The atom is passed at focused-source scope. Conventional setwise TV remains
outside this artifact. No global Lake or trusted-boundary registration was
performed in this delegated task.

## 05. Focused replay

Command:

```sh
lake env lean \
  Research/NoiseSelectedRectification/R4BranchAdaptedProbabilityDensityCertificates20260924.lean
```

Result: passed. Every printed declaration depends only on `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` appears.

## 05 integration replay

Registered target builds and the full trusted-boundary replay passed. The
consolidated replay checked 15,128 `VPSP` declarations; coverage was 565 cited
/ 1,261 closure sources / 0 missing / 0 uncovered, and `git diff --check`
passed.
