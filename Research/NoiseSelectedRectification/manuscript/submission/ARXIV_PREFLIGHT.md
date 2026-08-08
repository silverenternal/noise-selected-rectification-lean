# arXiv preflight

## Recommended route

Upload the English manuscript source as a preprint first, then submit the
same scientific version to the journal after checking its current policy.
The arXiv record establishes a public timestamp; it does not replace peer
review or journal acceptance.

## Source bundle

Upload only the English submission source and the files it needs:

```text
en/main.tex
figures/fibre_selection.pdf
main.bbl (only if a BibTeX-generated bibliography is later introduced)
```

Keep this source-tree layout when preparing the archive: `en/main.tex`
includes `../figures/fibre_selection.pdf`.  There are no custom class files.
Compile the exact archive locally before upload; do not omit the figure or
flatten the tree without updating the relative path.
Do not upload the Chinese companion, Lean build artefacts, local PDFs, logs,
or repository-wide source tree unless they are intentionally part of a public
supplement.

## Before clicking submit

- [ ] Add the final author list, affiliation, institutional email, ORCID, and
      accurate declaration to the English manuscript or arXiv metadata.
- [ ] Run the arXiv TeX preview and resolve every AutoTeX error or warning.
- [ ] Select the category only after checking the current arXiv taxonomy;
      `math.CA` is a plausible primary category for this real-analysis/Laplace
      asymptotics manuscript, but is an author/moderator decision, not a claim
      made by this repository.
- [ ] Choose a license deliberately after reading its terms and the target
      journal's then-current preprint policy.
- [ ] Check whether your account needs endorsement for the selected category.
- [ ] After the journal decision, update the arXiv record with the DOI and
      final bibliographic reference when permitted.

## Journal boundary

JMAA's public page lists mathematical-analysis areas including real and
harmonic analysis and probability, and exposes its current Guide for Authors.
Verify that Guide at submission time: automated access can be incomplete and
publisher policies can change.
