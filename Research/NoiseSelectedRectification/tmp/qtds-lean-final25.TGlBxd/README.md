# Online Resource 1 — Lean 4 source companion

## Article metadata

- **Article:** *Preimage Selection and Parabolic Dynamics on a Noncompact Hitting Layer*
- **Journal:** *Qualitative Theory of Dynamical Systems*
- **Authors (in order):** Yuguo Li; Geng Bo; Jiajun Xu; Jiabin Yu
- **Affiliation:** Department of Artificial Intelligence, College of Information Engineering, China Jiliang University, No. 258, Xueyuan Street, Qiantang District, Hangzhou, 310018, Zhejiang, China
- **Corresponding author:** Jiabin Yu
- **Corresponding-author email:** justin@cjlu.edu.cn
- **Corresponding-author ORCID:** https://orcid.org/0009-0009-9074-1665
- **Article DOI:** To be assigned after publication.

## Caption

**Online Resource 1.** Lean 4 source archive checking selected exact fibre/residual identities, profile-cell geometry, Gaussian root-packing bounds, and posterior-law interfaces for the article. The archive is supporting evidence, not a formalization of the full paper. It does not formalize the global dominated-convergence/integration arguments or the exact basin, local-stability, parabolic orbit/path, crossover, or entrance-time theorems. Some constants, tube conventions, and Gaussian normalization conventions differ from the displayed article; consult `COVERAGE_AND_LIMITS.md` and `MODULE_MAP.txt` before interpreting any checked statement.

## Contents

- 95 project-local Lean source modules: the 11 direct entry points in `MODULE_MAP.txt` and their frozen import closure.
- `lakefile.lean`, `lake-manifest.json`, and `lean-toolchain` with Lean 4.32.1 and the Mathlib revision pinned in the manifest.
- `scripts/QTDSCompanionTrustedBoundary.lean`, a scoped audit over imported `VPSP` declarations.
- `MODULE_MAP.txt` and `COVERAGE_AND_LIMITS.md`.

The source modules are the project-local source closure, not a vendored copy of Lean or Mathlib. Lake fetches the pinned dependencies when building in an environment with network access.

## Frozen provenance

The modules were selected from source commit `690d2458396f120725b139c5a317c2731fa7aecf` (tree `f5db5623511e0b235968620bc4e272ff769d5159`), dated 2026-08-18. The Lean sources are kept at that frozen state; the QTDS manuscript contains later dynamical results that are outside this companion's formal coverage.

## Rebuild

With Lean 4.32.1 and Lake installed, from the extracted archive root:

```sh
lake build
lake env lean scripts/QTDSCompanionTrustedBoundary.lean
```

In the fresh-source replay of the exact current candidate archive on 2026-10-25, `lake build` completed 8,750 jobs and the trusted-boundary checker reported 2,369 checked `VPSP` declarations. The only logical dependencies reported were `propext`, `Classical.choice`, and `Quot.sound`. All nine reused Lake dependency revisions matched the pinned manifest. The package-level replay logs are `verification/lean_build_replay_20261025.log` and `verification/trusted_boundary_replay_20261025.log`. A Lean-workstream-owner review and author sign-off of the exact archive hash is still required.
