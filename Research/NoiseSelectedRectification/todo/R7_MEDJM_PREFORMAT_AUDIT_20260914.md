# R7 Mediterranean Journal of Mathematics preformat audit (2026-09-14)

Status: **bounded preformat audit only.  The active R7 source is not yet a
MedJM-formatted submission package.**

This record independently checks the active eleven-page R7 manuscript against
the readable official Springer instructions for *Mediterranean Journal of
Mathematics* (MedJM).  It does not verify a journal ranking, scope acceptance,
priority, publisher acceptance, or final publisher compliance.  In particular,
a local `article`-class replay cannot establish a MedJM printed-page count.

## Exact inputs and official locators

**Local source checked.**

* `manuscript/r2_beta_phase/log_tail_main.tex`, SHA-256
  `08ecd6087d23db75b42a04f2e28d4a087d3b164552caeed32d56a19e9f2a7d79`.
* Its contemporaneous PDF was `log_tail_main.pdf`, SHA-256
  `716e6c6b24d849dd7e6ea9a82b0817fc95de8c9be6c99c31f45345fb32a8d49a`;
  `pdfinfo` reports eleven A4 pages.

**Official pages recovered on 2026-09-14.**

* Springer submission instructions:
  <https://link.springer.com/journal/9/submission-guidelines>
  (canonical link; page title `Submission guidelines | Mediterranean Journal
  of Mathematics | Springer Nature Link`).  The readable page was retained
  transiently during this audit with SHA-256
  `7efe6feb0d7a1c7048139b29d788e129880dfedc21c0ac9d42bf857e87159bf9`.
  Relevant exact HTML section anchors are
  `#Instructions for Authors_Manuscript Submission`,
  `#Instructions for Authors_Title Page`,
  `#Instructions for Authors_The Editorial Process`,
  `#Instructions for Authors_Research Data Policy and Data Availability Statements`,
  `#Instructions for Authors_Competing Interests`, and
  `#Instructions for Authors_Classification code`.
* The official class archive linked from that page:
  <https://media.springer.com/full/springer-instructions-for-authors-assets/zip/814998_birkjour.zip>.
  Downloaded archive SHA-256:
  `64762ef1504257b35ff8b7e77aae6a3616e8e2e5dae1a378c2906a65cd4658c8`.
  It contains `birkjour.cls` and `bjourdoc.tex`; the sample documents the
  front-matter commands `\author`, `\address`, `\email`, `\subjclass`,
  and `\keywords`.
* Official scope page, used only for the local length caveat:
  <https://link.springer.com/journal/9/aims-and-scope>.  Its recovered
  `div#aimsAndScope` says submissions should generally be no more than 20
  printed pages.  This is not a statement that the current eleven A4 pages
  satisfy that limit.

The provider page currently says both that LaTeX is required and that the
final accepted document must be transformed with `birkjour.cls`; it also says
the first line should be `\documentclass{birkjour}`.  The audit therefore
treats a successful `birkjour` source-and-PDF replay as a required package
task before any format-compliance statement, rather than trying to resolve
that timing language by inference.

## Requirement-by-requirement result

| Official requirement recovered | Current source evidence | Result |
| --- | --- | --- |
| Submission is unpublished, not simultaneously considered, and approved by all authors/institutions. | No repository artifact can establish these author facts. | **author attestation pending** |
| Submit all editable source files at each submission/revision; manuscript text in LaTeX or `.docx`. | `log_tail_main.tex` is LaTeX and all eight direct `\input` files resolve locally.  The final archive has not been assembled. | **partial** |
| MedJM requires LaTeX; page calls for `birkjour.cls`, says the first line should be `\documentclass{birkjour}`, and discourages personal layout/font changes. | Active line 1 is `\documentclass[11pt]{article}` and line 2 sets an A4/one-inch `geometry` layout.  No `birkjour.cls` is in the source tree and no official-class replay exists. | **missing** |
| Title page: concise informative title; author names; affiliations; corresponding-author indication and active email; ORCID if available. | Title exists.  The only author field is `\author{Working draft}` (line 10); no affiliation, corresponding email, or ORCID is present. | **missing author metadata** |
| Abstract must be 150--250 words, with no undefined abbreviations or unspecified references. | The literal abstract between the environment markers counts as 159 alphabetic tokens under the recorded `awk` procedure.  It has no citation command.  Abbreviation quality remains editorial judgment. | **numeric length passed; prose screen pending** |
| Provide 4--6 indexing keywords. | Line 36 has five semicolon-delimited entries. | **passed** |
| Manuscript must include 2000 Mathematics Subject Classification codes; classification section asks for an appropriate MSC number. | No `\subjclass`/MSC command or visible MSC code occurs in the active source. | **missing** |
| Include relevant statements/declarations; competing interests must be supplied through the interface, and the page says absent relevant declarations are incomplete. | No `Statements and Declarations`, funding, competing-interest, contribution, or data-availability section occurs in the active source.  Whether particular ethical/consent statements apply is an author fact. | **missing/pending author determination** |
| All original research must include a data-availability statement. | No such statement is present.  A theorem-only article may state truthfully that it generated/analysed no research dataset only after author confirmation. | **missing** |
| Figures/tables must be necessary and referenced; if supplied, figures must meet stated colour/resolution/font rules. | No `figure`, `table`, or `\includegraphics` command occurs. | **not applicable at this revision** |
| Avoid overfull/underfull boxes; check equation width, hyphenation, and page breaks. | Current `log_tail_main.log` has no `Overfull \hbox`, `Underfull \hbox`, undefined-reference, or undefined-citation diagnostic.  This is only an `article`-class check. | **passed locally; repeat in official class** |
| Used fonts must be embedded. | `pdffonts log_tail_main.pdf` lists every reported font with embedded=`yes`. | **passed locally; repeat in official class** |
| Authors using generative LLMs must document that use in Methods or a suitable manuscript location; an LLM cannot be an author. | The repository cannot establish the authors' process or declarations.  `Working draft` is not an acceptable human author identity. | **author determination pending** |

The guideline text calls the codes “2000 Mathematics Subject Classification,”
while the downloaded `birkjour.cls` labels its `\subjclass` output
“Mathematics Subject Classification (2010).”  This audit does not choose
between those legacy template/page labels.  The package should include an
appropriate current MSC code in `\subjclass{...}` and retain the dated
official evidence; a final submitter should resolve any editor-specific
instruction shown by the submission system.

## Reproducible checks run

From `Research/NoiseSelectedRectification`:

```sh
pdfinfo manuscript/r2_beta_phase/log_tail_main.pdf
pdffonts manuscript/r2_beta_phase/log_tail_main.pdf
rg -n 'Overfull \\hbox|Underfull \\hbox|Undefined references|There were undefined references|LaTeX Warning:.*undefined' \
  manuscript/r2_beta_phase/log_tail_main.log
rg -n '^\\input\\{' manuscript/r2_beta_phase/log_tail_main.tex
sha256sum manuscript/r2_beta_phase/log_tail_main.tex \
  manuscript/r2_beta_phase/log_tail_main.pdf
curl -L --max-time 45 -sS \
  'https://link.springer.com/journal/9/submission-guidelines' -o medjm-guidelines.html
curl -L --max-time 45 -sS \
  'https://media.springer.com/full/springer-instructions-for-authors-assets/zip/814998_birkjour.zip' \
  -o birkjour.zip
unzip -l birkjour.zip
```

The abstract count was obtained reproducibly from the active source:

```sh
awk 'BEGIN{p=0} /\\begin\\{abstract\\}/{p=1;next} /\\end\\{abstract\\}/{p=0} p{print}' \
  manuscript/r2_beta_phase/log_tail_main.tex |
  sed -E 's/\\\\\\([A-Za-z]+\\)|\\\\[A-Za-z]+|\\$|\\{|\\}|\\^|_|~//g' |
  tr -cs '[:alpha:]' '\\n' | awk 'NF{n++} END{print n}'
```

## Official-class technical preflight

After this audit, a separate 2026-09-14 technical preflight copied the
official downloaded `birkjour.cls`, the current eight-input source closure,
and no class-file modifications into `/tmp/nsr_medjm_preflight_v2`. It
replaced only the class declaration with `\documentclass{birkjour}` and
removed the local `geometry` line; the existing working-draft author
placeholder was retained solely to test compatibility. It ran twice:

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdfinfo log_tail_main.pdf
rg -n '(LaTeX Warning|Undefined|Overfull|Underfull|! )' \
  /tmp/nsr_medjm_preflight_v2_build2.log
```

The official class loaded and both runs exited zero, producing a 13-page PDF.
This establishes only that the source closure is class-compatible enough to
begin conversion. It is **not** a clean format pass: the final log retained
six overfull boxes (20.67pt, 16.82pt, 1.15pt, 13.61pt, 9.92pt, and 7.28pt),
and the first run warned that the class expects the abstract before
`\maketitle`. The second run resolved ordinary cross-references, but the
layout failures remain. The conversion stays incomplete pending official
front-matter ordering, author-approved metadata/declarations, and source
line-break/equation fixes followed by a fresh official-class rendering audit.

## Package checklist before a format decision

1. Obtain the human author-approved title, names, affiliations, country/city,
   corresponding author/email, and available ORCIDs; replace the working
   placeholder and add an `\address`/`\email` block per author.
2. Add 2000/otherwise editor-confirmed MSC classification using
   `\subjclass{Primary ...; Secondary ...}`; preserve five keywords.
3. Obtain author-approved statements for funding, competing interests,
   author contributions, data/code/material availability, and any applicable
   ethics/consent disclosures.  Add the required statements before the
   references and enter interface-only declarations at submission.
4. Obtain an author attestation for exclusivity, author/institution approval,
   originality, permissions, accurate authorship, and any AI-use disclosure.
5. Copy the official `birkjour.cls` and the complete active source closure
   into a clean staging directory.  Convert only after preserving source
   identity: replace the class declaration, remove local geometry/layout
   overrides, use the supported front-matter commands, and do not modify the
   downloaded class file.
6. Run the official-class build at least twice with `pdflatex -halt-on-error`,
   inspect PDF page count, fonts, bibliography, equations, references,
   overfull/underfull diagnostics, hyphenation and page breaks.  Page count
   must then be compared with the official “20 printed pages” guidance.
7. Archive the exact `.tex` closure, `birkjour.cls`, any figures/data/code or
   explicit no-data statement, final PDF, build log, hashes, and a dated copy
   of the official instructions.  Upload the resulting complete editable
   source set and PDF through the journal system only after the independent
   proof/priority/Q2 gates outside this audit are satisfied.

## Decision boundary

This record identifies a concrete publisher-format work package.  It does
not promote R7 to `submission_ready`, does not select MedJM, and does not
establish a Q2 classification or a claim of originality.  The existing
theorem-level primary-source, Q2-provider, and publisher-release gates remain
separate from the local checks above.
