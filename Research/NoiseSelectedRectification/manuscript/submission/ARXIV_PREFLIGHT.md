# Historical arXiv preflight — not a current source manifest

The source paths and build instructions below describe an earlier manuscript,
not the current multi-file, three-figure QTDS working draft. Do not use this
file as an upload list. Any preprint remains an author decision and requires
a newly verified bundle and policy check. See the [current QTDS task table](todo.json).

## Optional preprint route

An arXiv upload is an author decision, not a prerequisite for QTDS submission.
Before uploading, verify QTDS's then-current preprint policy and any disclosure
required in the journal submission interface. The arXiv record establishes a
public timestamp; it does not replace peer review or journal acceptance.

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

QTDS's current [submission guidelines](https://link.springer.com/journal/12346/submission-guidelines)
require all editable source files, an active corresponding-author email,
relevant declarations, and a data-availability statement for original research
articles. The author must re-open the guideline and verify the preprint policy
and disclosure fields immediately before submission: policies and the portal
can change.
