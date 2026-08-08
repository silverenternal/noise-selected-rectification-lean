# P4 submission-readiness gate

## Passed content gates

- One precise theorem is stated for the periodicity-free uniformly-separated
  simple-root profile class; periodic profiles are an admissible corollary,
  and no theorem for arbitrary noncompact fibres is claimed.
- The finite-noise object is the normalized ambient posterior, not a tagged
  branch measure or a local coefficient series.
- The proof route is explicit: profile geometry → literal allocation and
  global tail → sheet DCT → lower-order isolated mass → normalization
  and bounded-Lipschitz convergence.
- The sharpness result is an actual normalized posterior family, not merely a
  divergent formal series.
- Comparator claims state theorem-level differences rather than historical
  priority or blanket novelty.  Ievlev (2026), CoCoS (2026), and Cottom--Olsson
  (2026) are cited as comparators and are not used in the proof.
- Lean support and its boundary are reproducible through
  `REPRODUCIBILITY.md`.

## Required author actions before submission

1. Confirm the author metadata, affiliation, institutional email, ORCID,
   acknowledgements, funding, and conflict declarations in the submitted
   revision.  Do not infer or fabricate any of these fields from a template.
2. Recheck the chosen journal's current LaTeX class, reference style, length,
   and supplementary-material policy at submission time.
3. Have a human analyst independently read the analytic proof, especially the
   root-cell Gaussian bound and the physical-complement decomposition.
4. Re-run the commands in `REPRODUCIBILITY.md` in a clean checkout and archive
   the resulting command logs with the submitted revision.

The package is content-complete for technical review after these author-side
metadata and independent-read steps.  It does not promise acceptance or claim
that formal verification proves empirical pharmacology.
