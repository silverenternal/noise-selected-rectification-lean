# Submission checklist

## Inputs that require author confirmation

- [ ] Author order, affiliations, institutional emails, and corresponding author.
- [ ] ORCIDs where the authors choose to provide them.
- [ ] Accurate funding and acknowledgements.
- [ ] Accurate competing-interest declaration for every author.
- [ ] All authors confirm originality, authorship, and absence of concurrent
      submission.
- [ ] Preprint, prior-version, related-work, and reuse disclosures are accurate.

## Scientific package

- [ ] en/main.tex is the submission manuscript; the Chinese source remains a
      private collaboration companion.
- [ ] P1_UNIFORMLY_SEPARATED_PROFILE_THEOREM.md and
      P3_SHARPNESS_AND_COMPARATOR_CLOSURE.md are included as supplementary
      proof/reproducibility material if the journal allows it.
- [ ] A human analyst has checked the root-cell Gaussian bound, the
      physical-complement decomposition, and the normalization argument.
- [ ] Citation details, theorem numbering, and all mathematical notation have
      been read by an author, rather than only compiled.

## Reproducibility archive

- [ ] In a clean checkout, run the two Lean commands in ../REPRODUCIBILITY.md.
- [ ] Compile en/main.tex twice with pdflatex.
- [ ] Archive terminal logs, source commit hash, PDFs, and the exact supplement
      uploaded to the journal.

## Submission-day journal check

- [ ] Open the current JMAA Guide for Authors through the official submission
      portal; verify manuscript format, anonymization policy, reference style,
      declaration forms, supplementary-file rules, and required metadata.
- [ ] Use the current submission portal rather than assumptions embedded in
      this repository. The official site can change after this checklist is written.
- [ ] Transfer the author-confirmed title-page fields into the journal's
      required location (separate title page or manuscript).

title_page_template.tex and cover_letter_template.md are templates only.
They deliberately contain no fabricated authorship, funding, or declaration.
