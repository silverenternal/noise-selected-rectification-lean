# QTDS manuscript–Lean companion interface audit

2026-11-24. This is a model-assisted, source-level coverage and provenance
check, not an independent human review, an author or Lean-owner sign-off, a
new full trusted-boundary run, or a claim of full-paper formalization. The
examined manuscript is `working-review-draft/main.tex` SHA-256
`462f9bd6674b697b9ce0fbfd92836edf8c621cff187196eb32733a9b868b1286`.
The examined frozen Online Resource 1 ZIP has SHA-256
`ee2b47cde0587a6319fffcae3b510f1aedbe3e81f7d0b9d92ffc3b6bb927278d`;
its `README.md`, `COVERAGE_AND_LIMITS.md`, `MODULE_MAP.txt`, selected source
statements and checker were inspected after extraction. Existing replay
records are evidence for their precisely described scope only.

## Manuscript claims checked against the archive

| Working manuscript statement | Source-level evidence and qualification |
| --- | --- |
| Selected exact fibre and residual identities | `P1UniformlySeparatedCleanFibreClass.lean` contains `forward_sheet_normal_form`, `energy_at_isolated`, and `forward_eq_zero_iff` (lines 64, 103, 138). These apply to its `UniformlySeparatedSimpleRootProfile` structure, whose nonempty roots, `C³`, shared-radius separation, local coercivity and literal exterior gap are explicit fields. This is not a proof for arbitrary continuous profiles. |
| Profile-cell geometry and root packing | `P2StrictProfileTubeGeometry.lean` gives the displayed strict-tube measurability/disjointness interfaces; `P2ProfileRootCountability.lean` gives `root_set_countable` and `summable_rootGaussian` (lines 47, 326). The broad manuscript wording “selected ... geometry” is supported; it does not assert every displayed geometric constant or every Jacobian identity. |
| Complement gap | `P2ProfileLiteralComplementGap.lean:49` gives a positive gap on its own strict union. Its sheet strip is `abs y < 1/2`, and the bound is `min (rho²/4) (eta²/4)` for its derived radius. This is **not** verbatim the manuscript's `S_rho` and `min{rho⁴,(1-rho)² eta²}`. Both the archive limits and current manuscript caption warn against equating conventions. |
| Root-cell mass | `P2ProfileIsolatedTubeMass.lean:199` proves a per-cell bound using `isolatedGaussianMassConstant c rho`. The manuscript's stated constant is not asserted to be that Lean constant. The archive also has a result about an existentially chosen root-union radius, not an automatic proof that every radius used in every manuscript display is identical. |
| Posterior-law interfaces | `P2ProfilePosteriorMeasure.lean:224,236` proves bounded-continuous-test and bounded-Lipschitz convergence of its named posterior measure to its named ambient sheet law. `P2ProfileRootPosteriorRemainder.lean:28` proves a selected root-union posterior remainder tends to zero. These are real theorem statements rather than merely definitions; their exact measure, hypotheses, radius and integral conventions matter. |
| Coverage exclusions for new work | The working manuscript's Code Availability explicitly excludes scalar capture, branch criterion **and** comparison, parameter window, basin, parabolic paths, crossover and entrance-time theorems. The frozen source predates these additions; the independent QT13 conditional-root candidate is not in the manuscript and is likewise not claimed as covered. The shorter caption does not enumerate every new appendix but says the full paper is not formalized. |

### Important precision: dominated convergence and evidence

The manuscript's phrase “does not formalize the global analytic integration
arguments” and the frozen archive's similar blanket wording are overly broad
if read as saying that no dominated convergence or no global evidence limit
is checked. In fact:

- `P2ProfileSheetEvidence.lean:196–218`,
  `profileSheetRescaledDensity_integral_tendsto`, explicitly applies
  `tendsto_integral_filter_of_dominated_convergence` to the selected-sheet
  rescaling.
- `P2ProfileFullEvidence.lean:25–48`,
  `fullProfileEvidence_scaled_tendsto`, establishes a whole-space evidence
  scaling limit under the Lean profile structure, in terms of a two-dimensional
  integral of `profileSheetRescaledLimitDensity`.
- `P2ProfilePosteriorMeasure.lean:190–240` uses the resulting normalized
  integral-defined law to prove the test-function and bounded-Lipschitz
  interfaces. These statements do not by themselves show that *every displayed
  manuscript derivation, constant, exact radius or one-dimensional closed
  coefficient formula* has been formalized in identical notation.

For example, `P2ProfileGaussianDensity.lean:26–40` uses the **unnormalized**
ambient Gaussian `exp(-(x²+y²)/2)`, whereas the manuscript's probability
prior includes `(2π)⁻¹`; the unnormalized evidence coefficient has the
corresponding common `2π` factor. Normalizing each finite measure cancels this
common factor. The selected Lean limit is expressed as a two-dimensional
integral; the inspected entry-point declarations do not state the manuscript's
one-dimensional integral evaluation in the same form. Absence from those
entry-point declarations is not a proof that no imported theorem could derive
it. Source search and this audit should not be used to claim an exhaustive
formal-equivalence proof.

A more accurate candidate wording, subject to review and synchronizing the
frozen archive or documenting its differing wording, would say that the
companion **does check selected dominated-convergence, global evidence and
posterior interfaces in its stated conventions**, while not claiming an
exact formalization of all the article's analytic derivations or dynamical
results. It should continue to name the four added topics as excluded and
point to the precise constants and radius differences. Do not silently edit
the frozen archive or present a new wording as owner-approved.

## Missing log paths and historical date ambiguity

The source ZIP's root `README.md` points to package-level files
`verification/lean_build_replay_20261025.log` and
`verification/trusted_boundary_replay_20261025.log`. Its
`COVERAGE_AND_LIMITS.md` separately points to `verification/lean_build.log`
and `verification/trusted_boundary.log`. **None of these four paths is in
the source ZIP.** The surrounding repository has all four exact files:

| Repository file under `verification/` | SHA-256 | File contents / provenance limit |
| --- | --- | --- |
| `lean_build.log` | `50a7d9cdc8f4b870546e418396bb3dfb150181d2e74ce9837e0879213ac36e45` | Ends `Build completed successfully (8750 jobs).`; mtime 2026-10-23 20:32:34 +08. Its content does not independently date the run or identify a ZIP hash. |
| `trusted_boundary.log` | `655c613fe0edc5d0a2af8753b913ac8aca56b08af2e33bb9db3f5db3f13e5a79` | Contains the `2369 VPSP declarations` message; mtime 2026-10-23 20:32:37 +08. |
| `lean_build_replay_20261025.log` | `d10b5352f0f74e26e5ef48be07250920fcadc412f28be36e6d96b6e9178a1605` | Ends with 8,750 jobs; mtime 2026-10-25 12:38:10 +08. Its bytes differ from `lean_build.log`. |
| `trusted_boundary_replay_20261025.log` | `655c613fe0edc5d0a2af8753b913ac8aca56b08af2e33bb9db3f5db3f13e5a79` | Same bytes as `trusted_boundary.log`; mtime 2026-10-25 12:38:14 +08, insufficient by itself to establish which run produced identical content. |

The prior `formal-companion/README.md` describes an October 23 build and
checker run; the frozen ZIP README describes an October 25 run; the frozen
`COVERAGE_AND_LIMITS.md` associates the generic `trusted_boundary.log` name
with October 25. Its identical content across named runs, lack of embedded
timestamp, and the generic file's October 23 mtime mean that its exact run
identity cannot be established from bytes alone. The mtime may be changed and
is supporting context, not cryptographic provenance. The 2026-11-24 replay
is separately recorded from a fresh source extraction with checked pinned
local dependency revisions; it is not a new uncached dependency download.

When preparing any log handoff, include the **actual** corresponding files
and checksums for both pairs of existing paths, explain their documented date
ambiguity, and verify extraction into the source tree without overwriting the
source README. Whether and how these logs become publicly accessible remains
an author/Lean-owner and portal decision. Both the original frozen source
hash and any revised candidate's distinct hash must remain traceable.

## Quantifier clarification from later source inspection

The archived `P1StratifiedTaggedPosteriorLaw.BoundedLipschitzConverges`
definition is `∀ test, IsUnitBoundedLipschitz test → Tendsto ...`: the
limit is asserted separately for each fixed test. Its displayed definition
does not itself quantify a supremum over the test class or state convergence
of that supremum metric. The companion also has a theorem for each fixed
bounded continuous test. Standard equivalences may be available elsewhere,
but are not claimed as having been established in this archive by this audit.
See `QT_LEAN_BL_TEST_SCOPE_20261124.md` for exact paths and caveats. This
clarification concerns what is directly formalized; it does not refute the
article's independently argued mathematical BL convergence statement.
