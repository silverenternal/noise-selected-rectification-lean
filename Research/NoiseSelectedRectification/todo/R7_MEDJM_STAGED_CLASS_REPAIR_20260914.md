# R7 MedJM staged official-class repair (2026-09-14)

Status: **technical preflight passed in an isolated staging copy only.** This
does not establish publisher compliance, author approval, journal fit, Q2
classification, originality, or submission readiness.

## Purpose and preserved boundary

`R7_MEDJM_PREFORMAT_AUDIT_20260914.md` recorded that the untouched source
closure built under the official `birkjour.cls` but had an
abstract-before-`maketitle` warning and six overfull boxes. This follow-up
tests whether these are tractable source-layout issues. It changes only files
under `/tmp/nsr_medjm_preflight_v2`; no canonical manuscript file, class file,
author metadata, declaration, or bibliography was changed.

The official class in the staging copy is byte-identical to the downloaded
archive class:

```text
SHA-256(birkjour.cls)
= e257a57fe0b91434c54fe99304ef8c7fa8abef30b36c08f98d5df74a649b9e46
```

## Staged edits

The staged `log_tail_main.tex` uses `\documentclass{birkjour}` and no local
geometry override, as in the earlier preflight. It then:

1. moves the abstract before `\maketitle`, as the official sample requires;
2. replaces the hand-set keyword line by the class's `\keywords{...}`
   command;
3. uses a shorter staged title/running title and a line-break-safe abstract
   sentence solely to test the narrow title/abstract measure; and
4. breaks the three overwide displayed reductions in `log_tail_section.tex`
   into aligned lines without changing their identities.

The shorter title and altered abstract prose are **not author-approved
manuscript text**. They demonstrate a clean class-layout path, not a proposed
submission title or an authorization to modify the canonical source.

## Reproducible result

From `/tmp/nsr_medjm_preflight_v2`, the following succeeded twice with exit
status zero:

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdfinfo log_tail_main.pdf
rg -n '(LaTeX Warning|Undefined|Overfull|Underfull|! )' log_tail_main.log
pdffonts log_tail_main.pdf
```

The final diagnostic scan had no matches. `pdfinfo` reports 13 pages at
`439.37 x 666.142` points, and every reported PDF font is embedded. The
resulting staged hashes are:

```text
a541b3070dd3f4008f67aebae8dbcef6e0dcca541bb54da0108eb0611cf31107  log_tail_main.tex
72c2dac05571d0b8c76db139afe3cce962a2f18c016fabe531e3f4d9d6d7ed07  log_tail_section.tex
7bbb6d541e5513b53120b96a1a84c953fbb0bc1a1d9a07315406c5c99c47e59d  log_tail_main.pdf
e257a57fe0b91434c54fe99304ef8c7fa8abef30b36c08f98d5df74a649b9e46  birkjour.cls
```

## Remaining release conditions

The preformat audit's author-controlled requirements remain open: approved
author names, affiliations, corresponding email and any ORCIDs; an
author-selected appropriate MSC classification; data-availability and other
required declarations; and all required originality, exclusivity, approval,
permissions, and AI-use attestations. The staged class conversion also needs
author-approved title/abstract/layout choices copied into a fresh source
closure, followed by a new independent official-class rendering audit.

The page count is a class-rendering fact only. It has not been compared by an
editor with the journal's printed-page policy, and cannot prove acceptance or
format compliance.
