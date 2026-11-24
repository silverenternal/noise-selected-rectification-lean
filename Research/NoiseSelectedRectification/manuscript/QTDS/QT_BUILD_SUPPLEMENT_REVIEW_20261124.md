# QTDS technical preflight — 2026-11-24

## Subsequent review-draft rebuild

The plotted smooth bump has support `[1/4,1/3]`; the comparison proof in
`branch-criterion-review.tex` was changed to allow that closed support. A
fresh temporary-source copy was compiled three times with `pdflatex
-interaction=nonstopmode -halt-on-error`. All three passes succeeded;
the third log showed no LaTeX warning, overfull box or undefined reference.
The 46-page PDF has SHA-256
`4e02537c95c0be9e48825cd448b3d82f47458b8445220dc08165c1fd18bf4b66`.
The source hash list was checked against the working directory. Rendered
pages 43 and 44 were reviewed for the changed proof and figure; no clipping
or overlap was observed. This supplements, rather than replaces, the
previous full-document inspection and does not indicate author approval.

Scope: QT01/QT07/QT09 preflight. The author, independent-review, supplement-owner and final upload approvals remain separate gates. This is not a submission-ready declaration.

## Frozen attachment replay-log location

The frozen Online Resource 1 ZIP's README names the 2026-10-25 replay logs
as package-level files, but the ZIP itself has no `verification/` directory.
Those logs exist in the surrounding project package's `verification/`
directory, not within an extraction of the attachment. The 2026-11-24 replay
logs are separately retained alongside this note. This is a handoff and
future-access gap: a reader with only the published attachment cannot follow
those relative paths. The frozen archive has not been silently modified.
Before final attachment sign-off, decide whether to supply the logs at an
approved persistent location or revise the attachment and then re-hash,
re-verify its contents and coverage, and obtain approval of that new hash.

## Local tools and frozen article

This machine has `/usr/bin/pdflatex` (pdfTeX 1.40.29, TeX Live 2026/Arch Linux), `/usr/bin/xelatex`, `fleqn.clo` at `/usr/share/texmf-dist/tex/latex/base/fleqn.clo`, and Lean `leanprover/lean4:v4.32.1`. Therefore the earlier task-table statement that the local TeX and Lean toolchains are unavailable does not describe this environment. `working-review-draft/main.tex` was absent during preflight, so the frozen upload candidate is the only manuscript tested here.

The frozen `QTDS_Main_Manuscript_Source_Candidate.zip` SHA-256 is `a5a7397371887fa6ef2240a2ecca30f72c2a302f0594be7494ddf6aaad0d9c21`. Its `main.tex`, `source/main.tex` and `upload-candidate/main.tex` are byte-identical, SHA-256 `a61299d237e473122f876178efe7ac6cad232f2a74c26d5c1314bad028aae925`.

Fresh extraction to `/tmp/qtds-20261124-article`, followed by three passes of `pdflatex -interaction=nonstopmode -halt-on-error main.tex`, succeeded. Third-pass output has no `undefined`, `Warning`, or `Overfull` messages. The PDF has 39 A4 pages and SHA-256 `66d63eb9a9da4087ec5a9d197ca2bebadfd54eebb4297aa300eaea310ebaee8b`. The first page was rendered and visually inspected; this was not a page-by-page review. These results apply only to the frozen source, not any later manuscript changes. Source files, three logs and PDF remain temporarily under `/tmp/qtds-20261124-article`. Author facts printed in the PDF still require author confirmation.

## Online Resource 1

`QTDS_Online_Resource_1_Lean_Source_Candidate.zip` SHA-256 is `ee2b47cde0587a6319fffcae3b510f1aedbe3e81f7d0b9d92ffc3b6bb927278d`, as recorded in the package. `unzip -t` passed. The archive contains 102 files including 95 local Lean modules, pinned toolchain/manifest, coverage notes, and scoped trusted-boundary script. Each of the 95 archived project Lean source files is byte-identical to its counterpart in the current checkout. The nine Lake dependencies' Git HEADs match the archive manifest exactly; tracked source changes were absent in those nine dependencies.

The checked-in historical logs `outputs/QTDS_Submission_Package/verification/lean_build_replay_20261025.log` and `trusted_boundary_replay_20261025.log` exist; package records report 8,750 Lake jobs and 2,369 scoped declarations checked on 2026-10-25. These are historical results, not this run.

A new clean-source replay was started from `/tmp/qtds-20261124-lean` using the exact extracted ZIP and a symlink to the locally revision-verified dependency cache. `lake build` output is `/tmp/qtds-20261124-lean/build-20261124.log`. At this report's creation it has not completed, and no present-tense pass is claimed. The separate scoped checker was also started against the current project build cache with its output at `/tmp/qtds-20261124-lean/root-cache-trust.log`; this is not the clean-source replay. Update this record only after checking process exit status.

The archived `COVERAGE_AND_LIMITS.md` specifically excludes the full global dominated-convergence/integration argument, exact basin, stability, parabolic parity/path, crossover and entrance-time laws. It also distinguishes several constants, domains, normalizations and common-radius assumptions. Any new branch-selection or dynamical extensions are outside the frozen attachment unless independently proven and added; never state that the archive formalizes the whole paper. Independent Lean-owner sign-off on this exact hash and coverage wording remains pending.

## Working review draft snapshot

The working draft appeared after the frozen baseline preflight. A snapshot of `working-review-draft/main.tex` (SHA-256 `b3f4247c42ffca2b836cda69641932aa7652a6e4c8652fe8be12cb9ee7767833`) and its included `branch-criterion-review.tex` (SHA-256 `518636c5947a41a8891519ab04eeb453c4f2188b13246bf89fdd57c7046edca1`) was copied with `Fig1.pdf` and `sn-jnl.cls` to `/tmp/qtds-20261124-working`. Three passes with `pdflatex -interaction=nonstopmode -halt-on-error main.tex` succeeded. The third pass had no messages matching `undefined|warning|overfull|error` case-insensitively. The resulting 41-page A4 PDF has SHA-256 `fc9bf59ea3047c9665d32283fbf492738ddbf2cc9c105178cbeb3a4d54d37358`. Rendered pages 38–41, containing the new appendix and following declarations/references, showed no apparent clipping or overlap. This was a limited visual review, not a page-by-page or mathematical audit. The visible declarations include author-confirmation placeholders and are not final; any source change requires a fresh build and audit.

### Fresh checker on the checkout cache

On this host, `lake env lean /tmp/qtds-20261124-lean/scripts/QTDSCompanionTrustedBoundary.lean` run from the project root exited 0 and reported `QTDS Lean companion trusted boundary checked 2369 VPSP declarations`. This invocation imported the checkout's existing build cache, not the freshly extracted package's newly built objects, so it is a useful separate scoped check and not yet a clean-package replay. Exact archived project Lean source files were independently byte-compared to the checkout as above. Its captured output is `/tmp/qtds-20261124-lean/root-cache-trust.log`. Owner approval remains outstanding.

### Clean-source Lean replay completed

The exact `ee2b47...278d` archive was freshly extracted into `/tmp/qtds-20261124-lean`; only the local dependency cache was reused after each of the nine Git revisions was matched against the pinned manifest. In that directory, `lake build` exited 0 and reported `Build completed successfully (8750 jobs)`; the build produced 95 project `.olean` files. Subsequently, from the same extracted directory and against its newly built objects, `lake env lean scripts/QTDSCompanionTrustedBoundary.lean` exited 0 and reported `QTDS Lean companion trusted boundary checked 2369 VPSP declarations`. Thus the earlier running status in this note is superseded by this completed fresh-source replay. Build output and checker output are retained respectively in `QT_LEAN_BUILD_20261124.txt` (SHA-256 `e100b4b156862d8a5ef517fb36e41feb8f9a0d0032e6f58f2b6f292eb6de6514`) and `QT_LEAN_TRUSTED_BOUNDARY_20261124.txt` (SHA-256 `655c613fe0edc5d0a2af8753b913ac8aca56b08af2e33bb9db3f5db3f13e5a79`). This verifies only the documented scoped archive, not the full paper or a separate independent owner sign-off.

### Updated working review snapshot

After the manuscript's branch and parameter-window appendices, figure and Lean coverage description were updated, a new snapshot was built in `/tmp/qtds-20261124-working-v6`. All three `pdflatex -interaction=nonstopmode -halt-on-error main.tex` passes exited 0. The third-pass log contains no case-insensitive match for `undefined|warning|overfull|error`; underfull layout warnings can still occur. The resulting PDF is 44 A4 pages, SHA-256 `726bef6934bf0c86d903c5a446b7747aabb5af55b3e33043dd6e5c9340c8434a`. Its exact inputs were:

| Input | SHA-256 |
| --- | --- |
| `main.tex` | `3f782f322b16d7d00c863445643da1135540a6e67e81aea01c22591e04505db8` |
| `branch-criterion-review.tex` | `81d551e0196512c217a50ed266a0050634c07815c9504f195f7e1a953795b825` |
| `parameter-window-review.tex` | `db2106ab4981913034038277d6f26ff7ff904f6e7e4856e9492c885cbc9f8c27` |
| `Fig1.pdf` | `50562bbbdfb6c8b86256711853cdd956cbf9698164a0bbd5c80fb4d9a6487de4` |
| `qtds_bump_entrance.pdf` | `682b9e7fe443e7f75bfb80d8183a5a8d3bd1943fe038cc6f44aa797fbbf15368` |
| `sn-jnl.cls` | `36d0c3273a59d48dc6a9c7b080dfa1ec50dc10229d8751568d1f2e490ffa5ecc` |

Rendered pages 2, 3, 39, 40 and 42 were visually spot-checked after the latest changes; text, displayed equation and figure showed no evident clipping or collision. This is not a 44-page review or proof audit. The declarations retain pending author-confirmation placeholders and thus cannot be represented as a final upload package. Changes to any listed input invalidate these exact build/hash observations until rebuilt.

### Updated review including scalar capture appendix

After `scalar-capture-review.tex` was added, all sources were copied to `/tmp/qtds-20261124-working-v7` and three passes of `pdflatex -interaction=nonstopmode -halt-on-error main.tex` succeeded. The third-pass log has no case-insensitive matches for `undefined|warning|overfull|error` (underfull layout notices remain). The resulting 45-page A4 review PDF was saved as `working-review-draft/QTDS_Working_Review_20261124.pdf`, SHA-256 `bdd8f5e3bb3071d6d9f8ec51a814da94c5146096981bc221119f6a616df5d73d`. The exact input hashes were checked against the live working directory before writing the PDF and saved as `working-review-draft/SOURCE_SHA256.txt`:

```text
d9f0acfc6fb8612279f70d4d8eb10590430b863fcb0aa9190068a12723dcb85e  main.tex
81d551e0196512c217a50ed266a0050634c07815c9504f195f7e1a953795b825  branch-criterion-review.tex
db2106ab4981913034038277d6f26ff7ff904f6e7e4856e9492c885cbc9f8c27  parameter-window-review.tex
ba109c444afd1b377f99ba26430ca2fff195cdafcfd994a923f30df4a3330473  scalar-capture-review.tex
50562bbbdfb6c8b86256711853cdd956cbf9698164a0bbd5c80fb4d9a6487de4  Fig1.pdf
682b9e7fe443e7f75bfb80d8183a5a8d3bd1943fe038cc6f44aa797fbbf15368  qtds_bump_entrance.pdf
36d0c3273a59d48dc6a9c7b080dfa1ec50dc10229d8751568d1f2e490ffa5ecc  sn-jnl.cls
```

Pages 38–41 were rendered and inspected, including the new scalar capture appendix; no clipping or overlapping text was apparent. This is a limited visual and build check, not a full page-by-page or proof review. The source and resulting PDF still carry declaration placeholders and require external review and author confirmation before any upload.

### Updated review with entrance-time figure definition and comparator text

The current seven inputs were snapshotted to `/tmp/qtds-20261124-working-v8`; three `pdflatex -interaction=nonstopmode -halt-on-error main.tex` passes succeeded. The final log has no case-insensitive `undefined|warning|overfull|error` matches; underfull notices remain. The 45-page A4 PDF was copied to `working-review-draft/QTDS_Working_Review_20261124.pdf`, SHA-256 `38fc195e84affcd310e143cd553306fea4be5c54cf854b811e69ede42cbebefc`. `sha256sum -c` confirmed all seven files match the snapshot before updating the review PDF and `working-review-draft/SOURCE_SHA256.txt`. The exact input list and hashes follow:

```text
10114373db465054db47ae0b75b7869ed4316b00ee5ffc3a239ccd63b219deaa  main.tex
587a7e8ddd50c8a506389a134fe29a47a60715f209b30c54acd5a49f5219cb6c  branch-criterion-review.tex
db2106ab4981913034038277d6f26ff7ff904f6e7e4856e9492c885cbc9f8c27  parameter-window-review.tex
ba109c444afd1b377f99ba26430ca2fff195cdafcfd994a923f30df4a3330473  scalar-capture-review.tex
50562bbbdfb6c8b86256711853cdd956cbf9698164a0bbd5c80fb4d9a6487de4  Fig1.pdf
682b9e7fe443e7f75bfb80d8183a5a8d3bd1943fe038cc6f44aa797fbbf15368  qtds_bump_entrance.pdf
36d0c3273a59d48dc6a9c7b080dfa1ec50dc10229d8751568d1f2e490ffa5ecc  sn-jnl.cls
```

Pages 22, 23 and 42–44 were rendered and spot-checked, including the new figure caption and declarations; no apparent clipping or collisions. This is not a full-page or proof review. The author-declaration placeholders and independent approval gates remain open; this PDF is for review, not upload.

### Updated review with interpolation and entrance-time clarification

The current seven inputs were snapshotted to `/tmp/qtds-20261124-working-v9`, followed by three successful passes of `pdflatex -interaction=nonstopmode -halt-on-error main.tex`. The final log contains no case-insensitive `undefined|warning|overfull|error` matches; underfull notices remain. The resulting 45-page A4 PDF was saved as `working-review-draft/QTDS_Working_Review_20261124.pdf`, SHA-256 `f482f551579eecd674edeca9ebbaa8b9044f78098326ba8fb0394c83d48b94a3`. Before updating the review PDF and `SOURCE_SHA256.txt`, all seven live inputs passed `sha256sum -c` against the snapshot:

```text
897d16e60b49c917f8e8369dcf5bf076da2c013cfbfd49eae6261861b52131c7  main.tex
587a7e8ddd50c8a506389a134fe29a47a60715f209b30c54acd5a49f5219cb6c  branch-criterion-review.tex
db2106ab4981913034038277d6f26ff7ff904f6e7e4856e9492c885cbc9f8c27  parameter-window-review.tex
ba109c444afd1b377f99ba26430ca2fff195cdafcfd994a923f30df4a3330473  scalar-capture-review.tex
50562bbbdfb6c8b86256711853cdd956cbf9698164a0bbd5c80fb4d9a6487de4  Fig1.pdf
682b9e7fe443e7f75bfb80d8183a5a8d3bd1943fe038cc6f44aa797fbbf15368  qtds_bump_entrance.pdf
36d0c3273a59d48dc6a9c7b080dfa1ec50dc10229d8751568d1f2e490ffa5ecc  sn-jnl.cls
```

Pages 15 and 19, containing the changed text, were rendered and visually spot-checked; no apparent clipping or collision was found. This does not constitute a full page-by-page or mathematical review. The independent review, author-declaration, and owner approval gates remain open; this is a review PDF, not an approved upload.

## Whole-document layout overview

The 45-page working PDF `f482f551579eecd674edeca9ebbaa8b9044f78098326ba8fb0394c83d48b94a3` was rendered in full at low resolution with `pdftoppm` and reviewed in three contact sheets on 2026-11-24. No obvious clipped page, missing figure, overlapping block, or anomalous blank page was observed at that overview scale. This is not a high-resolution line-by-line visual inspection, and author declaration placeholders remain. Modified pages were separately inspected at higher resolution as recorded above.

### Updated review with published scalar-map precedents

The seven current inputs were snapshotted to `/tmp/qtds-20261124-working-v10`, and three `pdflatex -interaction=nonstopmode -halt-on-error main.tex` passes succeeded. The third-pass log has no case-insensitive `undefined|warning|overfull|error` matches, though underfull notices remain. The 46-page A4 review PDF was saved as `working-review-draft/QTDS_Working_Review_20261124.pdf`, SHA-256 `a612e8134b33939d570a4db0738c5f577c4832bb482331fb534005380b7fa719`. All seven live source inputs passed `sha256sum -c` against the snapshot before PDF and `SOURCE_SHA256.txt` were updated:

```text
bbd5f23cb94d0b18ab947bebd641eb0585cd8e481d7409f65aa40746ff8ba462  main.tex
587a7e8ddd50c8a506389a134fe29a47a60715f209b30c54acd5a49f5219cb6c  branch-criterion-review.tex
db2106ab4981913034038277d6f26ff7ff904f6e7e4856e9492c885cbc9f8c27  parameter-window-review.tex
ba109c444afd1b377f99ba26430ca2fff195cdafcfd994a923f30df4a3330473  scalar-capture-review.tex
50562bbbdfb6c8b86256711853cdd956cbf9698164a0bbd5c80fb4d9a6487de4  Fig1.pdf
682b9e7fe443e7f75bfb80d8183a5a8d3bd1943fe038cc6f44aa797fbbf15368  qtds_bump_entrance.pdf
36d0c3273a59d48dc6a9c7b080dfa1ec50dc10229d8751568d1f2e490ffa5ecc  sn-jnl.cls
```

The newly added citations [11] and [12] resolve to bibliography entries. Pages 27–28 and 45–46 were rendered: the comparison paragraph has an inline scalar map split across the page boundary after a minus sign, and page 46 contains only the final bibliography entry. No clipping was seen, but these are editorial layout issues worth revisiting. This is a spot-check, not a full-page or proof review. Author declarations and external sign-offs remain pending.

### Updated review after formula line-break and bibliography changes

The exact seven-input snapshot in `/tmp/qtds-20261124-working-v12` passed three `pdflatex -interaction=nonstopmode -halt-on-error main.tex` passes. The third log has no case-insensitive `undefined|warning|overfull|error` matches; underfull notices remain. The output is 46 A4 pages, with SHA-256 `f5b7ba9cf68b67224266fa3f449fd4b271ccdbfce0a2dbd9a040d4bd641debec`, saved as `working-review-draft/QTDS_Working_Review_20261124.pdf` after checking all live inputs against the snapshot. `working-review-draft/SOURCE_SHA256.txt` records:

```text
972fb5580474606b2909f135a3518d14bcfb4161136c23f20af5c268c5c6d390  main.tex
587a7e8ddd50c8a506389a134fe29a47a60715f209b30c54acd5a49f5219cb6c  branch-criterion-review.tex
db2106ab4981913034038277d6f26ff7ff904f6e7e4856e9492c885cbc9f8c27  parameter-window-review.tex
ba109c444afd1b377f99ba26430ca2fff195cdafcfd994a923f30df4a3330473  scalar-capture-review.tex
50562bbbdfb6c8b86256711853cdd956cbf9698164a0bbd5c80fb4d9a6487de4  Fig1.pdf
682b9e7fe443e7f75bfb80d8183a5a8d3bd1943fe038cc6f44aa797fbbf15368  qtds_bump_entrance.pdf
36d0c3273a59d48dc6a9c7b080dfa1ec50dc10229d8751568d1f2e490ffa5ecc  sn-jnl.cls
```

Pages 27–28 and 45–46 were visually inspected. The inline scalar map is now entirely on page 28 rather than split across pages. The bibliography is readable, but its last entry still occupies page 46 alone; a local smaller-font command did not remove the extra page. No clipping was apparent. These spot checks do not constitute a full-layout or independent mathematical review, and author declarations and sign-offs remain outstanding.

### Complete 46-page review-PDF layout inspection

Inspected the internal working PDF with SHA-256 `f5b7ba9cf68b67224266fa3f449fd4b271ccdbfce0a2dbd9a040d4bd641debec`; `sha256sum -c SOURCE_SHA256.txt` confirmed all seven current source/input files matched the recorded snapshot at inspection time. It has 46 A4 pages. `pdftoppm -r 85 -png` rendered every page into `/tmp/qtds-20261124-full-layout/`; all 46 pages were visually reviewed through twelve four-page contact sheets, with the comparison and bibliography pages also previously inspected individually at 90 dpi. The latest three-pass compile log `/tmp/qtds-20261124-working-v12/pass3.out` had no matches for `undefined|warning|overfull|error` (it does contain underfull layout notices). `pdftotext -layout` was used to check each extracted final page-number line and search for literal `??` and Unicode replacement characters; `pdffonts` was used to check embedding.

Findings:

- All 46 extracted page footers correspond to sequential numbers 1–46. This review PDF has no running headers; none appeared accidentally clipped or overlapping. No completely blank page was found.
- No visual clipping or overlap of body text, displayed equations, two figures, tables, footers, or bibliography entries was apparent in the rendered pages. This is a visual check at the stated resolution, not a machine proof of every glyph or a detailed mathematical audit.
- Figure 1 and the time-scale table appear on page 4, the notation table on page 5, and Figure 2 on page 44. They remain inside the page, including their captions; small figure labels should still be checked at the intended print/display scale.
- The third-pass log reports no unresolved citations or references, and the extracted text contains no literal `??` or replacement characters. This is a technical reference check, not a source-accuracy or mathematical verification. The PDF lists 45 font entries; all are embedded.
- Page 43 ends with the `Funding.` label. On page 44, Figure 2 and its caption float before the associated funding placeholder, separating the heading from its value. Reposition the float or keep that heading and its following text together when preparing a later revision; rebuild and review affected pages afterward.
- Page 46 contains only the final bibliography entry and is otherwise largely blank. The previously attempted local small-font grouping did not eliminate this page. Pages 27–28 no longer split the inline scalar map across the page boundary.
- Several substantive declarations remain explicit author-confirmation placeholders on pages 43–44. The PDF is an internal review artifact; external mathematical review, confirmed author information, the Lean owner’s sign-off, and final authorization remain open.

### Rebuild after declaration float correction

A new exact seven-input snapshot was compiled three times in `/tmp/qtds-20261124-working-v13` using `pdflatex -interaction=nonstopmode -halt-on-error main.tex`; all passes succeeded and the third log had no case-insensitive `undefined|warning|overfull|error` matches (underfull notices remain). The output has 46 A4 pages, PDF SHA-256 `cef5cdf68bb5703966c2e36a63684283d190bcb5545b94de8bf8e2d88e7848d6`. All seven live inputs passed `sha256sum -c` before updating `working-review-draft/QTDS_Working_Review_20261124.pdf` and `SOURCE_SHA256.txt`:

```text
82424261e6b5829cfc55df8d4ef7b58f9e528fc77518f867d51a031a68766ee7  main.tex
587a7e8ddd50c8a506389a134fe29a47a60715f209b30c54acd5a49f5219cb6c  branch-criterion-review.tex
db2106ab4981913034038277d6f26ff7ff904f6e7e4856e9492c885cbc9f8c27  parameter-window-review.tex
ba109c444afd1b377f99ba26430ca2fff195cdafcfd994a923f30df4a3330473  scalar-capture-review.tex
50562bbbdfb6c8b86256711853cdd956cbf9698164a0bbd5c80fb4d9a6487de4  Fig1.pdf
682b9e7fe443e7f75bfb80d8183a5a8d3bd1943fe038cc6f44aa797fbbf15368  qtds_bump_entrance.pdf
36d0c3273a59d48dc6a9c7b080dfa1ec50dc10229d8751568d1f2e490ffa5ecc  sn-jnl.cls
```

Pages 42–46 were rendered and reviewed. The previous funding heading/value separation is fixed: both appear together on page 45 after the pending figure. The previous isolated last bibliography entry is also gone: page 46 now contains references 3–12. The tradeoff is that Figure 2 and its caption occupy page 44 alone, with substantial white space; no clipping or overlap was apparent. The earlier full 46-page inspection applied to the preceding PDF hash; this revision was visually rechecked on its affected last five pages, not independently re-reviewed in full. Author placeholders and approval gates remain open.

### Rebuild after Joannides–Le Gland citation

The seven current inputs were copied to `/tmp/qtds-20261124-working-v14` and compiled with three `pdflatex -interaction=nonstopmode -halt-on-error main.tex` passes. All exited 0; the third-pass output contains no case-insensitive `undefined|warning|overfull|error` matches (underfull notices remain). The 46-page A4 PDF was saved as `working-review-draft/QTDS_Working_Review_20261124.pdf`, SHA-256 `bcfc1ba981ce03890c02ad085118b4fb7134b5122fb61c457a0ddca09f6cfb87`, after all seven live inputs passed `sha256sum -c`. The refreshed `SOURCE_SHA256.txt` records:

```text
2762563fead26a58dfc42de08fdf45c63578a7c9719733258ec97a6b963a581e  main.tex
587a7e8ddd50c8a506389a134fe29a47a60715f209b30c54acd5a49f5219cb6c  branch-criterion-review.tex
db2106ab4981913034038277d6f26ff7ff904f6e7e4856e9492c885cbc9f8c27  parameter-window-review.tex
ba109c444afd1b377f99ba26430ca2fff195cdafcfd994a923f30df4a3330473  scalar-capture-review.tex
50562bbbdfb6c8b86256711853cdd956cbf9698164a0bbd5c80fb4d9a6487de4  Fig1.pdf
682b9e7fe443e7f75bfb80d8183a5a8d3bd1943fe038cc6f44aa797fbbf15368  qtds_bump_entrance.pdf
36d0c3273a59d48dc6a9c7b080dfa1ec50dc10229d8751568d1f2e490ffa5ecc  sn-jnl.cls
```

Rendered pages 27–28 and 45–46 were visually checked. The new Joannides–Le Gland citation resolves as [12] on page 28 with its bibliographic entry on page 46. Text, formulas and bibliography appear within margins with no apparent overlap. This checks the PDF and reference linkage, not the as-yet-unread theorem hypotheses. The previously noted standalone Figure 2 page remains, and author placeholders and external review/sign-off remain open. The earlier all-page review applies to an earlier PDF hash; this revision was visually checked on the affected comparison and bibliography pages.

## Rebuild after author-report comparison

After correcting the branch assumption wording and incorporating the recovered Joannides–Le Gland 1999 report, a fresh temporary-source copy was compiled three times successfully. Seven source hashes matched the working directory; the third log has no LaTeX warning, overfull box or undefined reference. The 46-page review PDF SHA-256 is `d3ddffc9c617b7b71c65d6d4718106d62e0746f52c6903fdc0d4d916761bc8f8`. Pages 28, 43 and 46 were rendered and visually checked; no clipping or overlap was observed. The full-document page check documented below applies to an earlier version, and the current draft still requires independent mathematical review and author approval.

## Rebuild after dynamics and journal-style reconciliation

The 46-page working source was rebuilt in a fresh temporary directory in three passes. Seven build input hashes match `SOURCE_SHA256.txt`, and the final log has no LaTeX warning, overfull box, or undefined reference. The PDF SHA-256 is `0ffaeae2fc9073719871f1da79c06e81b9bb749f1e6532869c88cad4a25946ec`. Pages 1, 28 and 43–46 were rendered; the updated abstract, Figure 2, declarations and references showed no observed clipping or overlap. The rendered abstract contains approximately 235 whitespace-separated tokens, including formula fragments. Fig. 1 SVG and PDF have the same canvas dimensions and were visually compared; both have the same panels and labeling. This is a working-draft check, not author sign-off or independent mathematical review.

## Rebuild after proof-preserving editorial compaction

After removing duplicated numerator, tightness and coefficient exposition and retaining the explicit noncompact tail estimates, compact-core argument and fixed-noise qualification, the current source was compiled three times from a fresh temporary copy. All seven source hashes matched, the final log showed no LaTeX warning, overfull box or undefined reference, and the 44-page PDF SHA-256 is `db9a4cd6accfff3d0258bd81285326b025ccb87f09e4bd174d7d49b004d481e8`. A separate model-assisted dependency audit of the compacted predecessor source is in `QT_EDITORIAL_COMPACTION_REVIEW_20261124.md`; afterward, the proof of the nonperiodic example was clarified and an empty-root example was added. Pages 10–11, 23–28 and 41–44 were rendered for a layout overview. This is not an independent human review or final approval.

### Final 45-page internal review package replay

The snapshot named in `/tmp/qtds-dependency-repair-path` was checked against all eight live manuscript inputs, then its 45-page PDF and source manifest were copied to `working-review-draft`. The internal review README now states eight inputs and 45 pages, and the author-facing reader-request record carries the exact current main/PDF hashes. Package-local audit references in `review/REVIEW_QUESTIONS.md` were converted to `../audit/` and both referenced files were verified present.

`QTDS_WORKING_REVIEW_NOT_FOR_SUBMISSION_20261124.zip` contains 43 files under `review/`, `figure-source/`, and `audit/` including all three manuscript figure PDFs, editable figure scripts and capture-layer CSV/SVG/PDF/PNG, both numeric CSV datasets, current dependency and scope-consistency audits, review prompts and the internal PDF. ZIP SHA-256 `40247c41ad5efd70d190f17fcbec3280a9477ea1b41d480896da688b159bea0d`; stored review PDF SHA-256 `22c7438b794410bf09d8a1902bd211b359e647796112d414e86688583a3d9a56`; main source SHA-256 `403bf1ff13879a221af0a3c9bf4882be8bffc70f1d5dec25e37ffeecdf959907`.

The ZIP passed its integrity check and was extracted afresh to `/tmp/qtds-zip-replay-9xzci14f`. From the extraction root, `sha256sum -c review/EXTRA_ASSET_SHA256.txt` passed for all 12 listed figure assets; from `review/`, `sha256sum -c SOURCE_SHA256.txt` passed for all eight manuscript inputs. Three independent `pdflatex -interaction=nonstopmode -halt-on-error main.tex` passes exited 0 and produced 45 A4 pages; the final output has no case-insensitive `undefined|warning|overfull|error` matches, though underfull notices remain. The extracted figure-generation scripts were executed: Figure 1 PDF and SVG were produced; the capture-layer and limiting-atom datasets regenerated byte-for-byte identical CSVs. Regenerated PDFs/SVGs themselves were not byte-identical to the stored assets, so this check does not assert bitwise figure reproduction; graphical output identity would require separate investigation. Replay outputs were confined to the extracted copy. This is an internal review package; independent mathematical review and the author and Lean-owner confirmations remain pending.

### Internal review package after capture-diagram relocation

The current eight-input snapshot was rebuilt in `/tmp/qtds-20261124-working-v15` with three successful `pdflatex -interaction=nonstopmode -halt-on-error main.tex` passes; the final log has no case-insensitive `undefined|warning|overfull|error` matches (underfull notices remain). The 45-page A4 review PDF SHA-256 is `0db00aa3bf92789105e13d1817ba0a7cabbdf13f7353ae8306755a57014410ce`; all eight live source hashes matched the snapshot before it and `SOURCE_SHA256.txt` were updated. The reader request was synchronized. The rebuilt `QTDS_WORKING_REVIEW_NOT_FOR_SUBMISSION_20261124.zip` SHA-256 is `fe7bed9558eb3b166c05e115369ca7ed8f782af2029eb645d57da31d2a981f7d`.

Pages 37–45 of this revised PDF were individually rendered at 75 dpi and visually checked, including Figure 2 after the scalar-delay proof on page 38, the subsequent appendix transitions, Figure 3, declarations and references; no clipping or overlap was apparent. Figure 3 still occupies page 43 alone with considerable white space. The earlier complete 46-page visual review in this log applies to its explicitly recorded earlier hash and is not claimed as a full review of this new PDF.

The final ZIP retains previous contents and includes `QT_FULL_LAYOUT_REVIEW`, `QT11_CAPTURE_ADVERSARIAL_AUDIT`, `QT12_WINDOW_QUANTIFIER_AUDIT`, `QT_PUBLISHED_VERSION_ACCESS_AUDIT`, and `QT03_MPMATH_CROSSCHECK` (Markdown and script). ZIP integrity passed; fresh extraction into `/tmp/qtds-float-replay-6zp42403` passed both the eight-source and 12-asset SHA-256 manifests, three new `pdflatex` passes with 45 output pages and no matches for the above final-log patterns, and both numerical-plot and capture-diagram CSVs regenerated byte-for-byte. The two relative audit links in packaged `REVIEW_QUESTIONS.md` resolve. Review and declarations remain pending, and none of these tests constitutes independent mathematical or author approval.

## Figure replay: raster comparison at 150 dpi

From a fresh extraction of the working review ZIP SHA-256
`fe7bed9558eb3b166c05e115369ca7ed8f782af2029eb645d57da31d2a981f7d`,
all three bundled figure generators were run on this host. Both the bundled
`review/Fig1.pdf`, `Fig2.pdf`, `Fig3.pdf` and the corresponding newly
regenerated PDFs were rendered using `pdftoppm -r 150 -singlefile -png`;
Pillow RGB image comparisons found identical dimensions and pixels in each
pair. This is a same-environment rendering check, not a claim that PDF/SVG
bytes are identical, that other environments render identically, that the
figures prove the results, or that the authors have approved them.

## Review-package handoff paths and added audits

The two figure-source READMEs now distinguish the repository paths from the
relative paths inside an extracted review ZIP. `EXTRA_ASSET_SHA256.txt` was
updated accordingly. Two further model-assisted audits, covering
supercritical paths and first entrance, were added under `audit/`. The
resulting 51-entry review ZIP SHA-256 is
`ff30375d2850a56bfa9c17f415cb842735ff30e03af934f1f3df5e33ce980ec9`.
Fresh extraction passed ZIP integrity, the eight source and twelve asset
hashes, and checks for the relevant README and audit targets. The manuscript,
PDF, figure-generating code and numerical data were not changed in this
package-only revision; the preceding build and pixel comparison therefore
apply to the same checked inputs. The new ZIP remains for internal review.

## Reference-list revision and standalone replay command

The preprint by Leonel, Ferreira and Oliveira is now attributed in the body
with its arXiv link and is no longer in the numbered reference list; the
parameter appendix cites the published Martin–Tang–Chialvo article instead.
This follows the literal reference-list direction in the journal's publicly
available guidelines, pending any author/editor verification of publication
status. The institutional 1999 research report remains identified separately;
whether it meets the journal's use of “published” remains unresolved.

The resulting working `main.tex` SHA-256 is
`462f9bd6674b697b9ce0fbfd92836edf8c621cff187196eb32733a9b868b1286`;
the 45-page review PDF SHA-256 is
`2fc27b3c95e184cf78abb07d866f0a84e6aa9d112303dd2c4e9ab56d5e5cb272`;
the internal review ZIP SHA-256 is
`dbb5968e6b11357f5e0878378d157957aed3d7618a687605121907550178f73e`.
The root-box candidate and its model-assisted audit are included as review
material only, not in the manuscript or Lean coverage. From the ZIP, the
repository's `manuscript/submission/check_review_bundle.py` verified eight
source and twelve asset hashes, three clean LaTeX passes, identical extracted
PDF text, both regenerated CSV files and 150-dpi pixel equality for all three
figures on this host. A deliberately incorrect expected ZIP hash was rejected.
Pages 26, 28, 38 and 45 of this new PDF were rendered at 90 dpi and checked;
no clipping or overlap was observed. Earlier complete-document inspection
applies to its explicitly recorded earlier PDF hash. Human mathematical review,
author confirmations and final release remain outstanding.

## Full review-PDF replay comparison

The reusable `manuscript/submission/check_review_bundle.py` now also renders
both the bundled PDF and the PDF built from the extracted exact sources using
`pdftoppm -r 85 -png` and compares every page as RGB pixels. On this host,
for review ZIP SHA-256
`dbb5968e6b11357f5e0878378d157957aed3d7618a687605121907550178f73e`,
all 45 page pairs matched; the preceding checksum, three-pass compilation,
PDF text, two CSV and three 150-dpi figure checks also passed. This covers
rendered page content in this environment, not cross-environment binary
identity, mathematical correctness, or author approval.

## Updated reader handoff for optional root-cell candidate

The reader questions now explicitly cover scalar capture and, if time permits,
the nonperiodic conditional root-cell candidate. The latter remains outside
the manuscript, its novelty has not been established, and the reader is
asked to compare RR-3675's relevant finite-root normal-coordinate results.
Four candidate/audit/precedent documents were added to the review ZIP; the
manuscript sources, PDF and figures were not changed. The 59-entry ZIP now
has SHA-256
`8a18d8c74db74aba7c322d0c5dbe075baf14bca44806df9b9da7033a6c3a357b`.
The reusable checker passed on its fresh extraction, including eight source
and twelve asset hashes, three LaTeX passes, PDF text and all 45 page renders
at 85 dpi, both CSV files and the three figure renders at 150 dpi on this
host. The reader handoff refers only to paths present in the ZIP; this is not
independent human review or author approval.

## Lean coverage wording and current review build

The frozen companion's checked declarations include selected dominated
convergence, whole-space evidence and posterior interfaces in its own
conventions. The working manuscript now reflects these actual theorems while
still excluding a claim of verbatim coverage of every analytic derivation,
constant or one-dimensional coefficient and retaining the stated dynamical
and new-result exclusions. The original frozen coverage note uses broader
exclusion wording, so harmonization and owner sign-off remain open; see
`QT_LEAN_MANUSCRIPT_INTERFACE_AUDIT_20261124.md`. No frozen archive was
changed. The scalar stopping-time sentence was also prevented from splitting
after its first word across pages 37–38.

The new `main.tex` SHA-256 is
`4b116b3fa7771200ec36b354b0fe4ac9ec0396d96c59b54d347c5f92aa8a2f90`;
the 45-page review PDF SHA-256 is
`fd0b5483b765c7073a16911ca6854dfd6c9eeb057c6f379c1137d31c781e9c7e`;
the internal review ZIP SHA-256 is
`e23f46e1ece1b775081d714a40c7fad3f75d6120fb2b1575f695ddcb4970462b`.
The standalone checker passed all eight source and twelve asset checksums,
three LaTeX passes, PDF text and all 45 85-dpi page renders, two CSV files
and the three 150-dpi figure renders on this host. Pages 37, 38, 44 and 45
were rendered at 90 dpi; pages 37 and 44 were visually inspected with no
apparent clipping. The previous full visual inspection applies to PDF
`2fc27b3c95e184cf78abb07d866f0a84e6aa9d112303dd2c4e9ab56d5e5cb272`;
this revision was not manually re-inspected in full. Independent human
mathematical review, author and supplement-owner sign-off remain outstanding.

## Figure legibility revision and 46-page review build

The three figures were adjusted for the manuscript's measured 372 TeX pt
text width; in the preceding version, some Fig. 1 and Fig. 3 labels had
shrunk to approximately 5 pt. Fig. 1 and Fig. 3 now use vertical panels,
Fig. 2 has slightly larger notes, and the Fig. 3 caption and generator README
say upper/lower. The formulas and datasets are unchanged. See
`QT_FIGURE_READABILITY_20261124.md` for dimensions, font-size estimates,
figure-scope limits and the page-count tradeoff.

The current `main.tex` SHA-256 is
`d18ad0c34bb4edc6e86a3bc22866cbffe1d36c19c8f0a3e5b3989b914715c68b`;
the 46-page PDF SHA-256 is
`6bebb9fffbec71dc9f3065e6c9b3643c3a355b595db42b1a98aa90656912c828`;
the 62-entry internal review ZIP SHA-256 is
`4820f673f76582489b3cdf9b7e98f95ce64d3d46f1ca7953ec119a2a3b865a00`.
The standalone checker passed eight source and twelve extra asset checksums,
three LaTeX passes, PDF text, all 46 pages rendered at 85 dpi, both CSV files
and all three figure renders at 150 dpi on this host. Pages 4, 39, 44 and 45
were visually inspected at 90 dpi. Earlier full manual-page reviews apply to
their stated previous hashes; final author approval, high-resolution display
checks and independent mathematical review remain open.

## Pagination correction and post-hoc quadrature archive

After the 46-page visual review of PDF `6bebb9ff...12c828`, the introductory
dynamics paragraph is kept together with the standard `needspace` package;
it is no longer split by a figure page and two tables. The global-selection
formula's formerly isolated “and” also moves alongside its display. A fresh
three-pass build is still 46 pages. Pages 3, 5 and 13 were rendered and
visually inspected; the previous full visual inspection applies to its prior
hash. The current `main.tex` SHA-256 is
`83c24c608c5ae7b89bc17df60c4dd6e34bfe6720397ee56d0cecd69cfa256c71`;
the working PDF SHA-256 is
`45009dddf1b393898f253008ebe4784064a3c7d4e25695387eef89b41c467d51`;
the 70-entry internal review ZIP SHA-256 is
`75863012c9ac417e0d19319de22c42bcca8c0711e5d7c6de567f6f4376a41c8d`.
The standalone checker passed eight source and nineteen asset checksums,
three LaTeX passes, PDF text, all 46 pages rendered at 85 dpi, two figure
CSVs and three figure renders at 150 dpi on this host.

The review ZIP also contains the separately labelled `numerics/posthoc-periodic/`
run; extraction and rerun reproduced its CSV and threshold table byte for
byte on this host. Its smaller epsilon values were chosen after the original
run failed its stated 5% composite criterion. This is post-hoc exploratory
corroboration, not a retroactive pass of the original criterion, an
independently registered confirmation, a certified error bound, or proof.
Independent human mathematics review and author approval remain outstanding.

## Current full-layout reviews and parameter-window numerical check

The current working PDF SHA-256
`45009dddf1b393898f253008ebe4784064a3c7d4e25695387eef89b41c467d51`
was visually reviewed page by page at 85 dpi, with selected figure and
statement pages at 150 dpi; see `QT_FULL_LAYOUT_45009_REVIEW_20261124.md`.
The distinct 44-page fallback PDF was also reviewed page by page; see
`QT_FULL_LAYOUT_FALLBACK_44_20261124.md`. Both reviews record remaining
final-size and author-confirmation limitations; neither is mathematical or
author approval.

A finite-grid direct-iteration check for the QT12 candidate is included in
`numerics/parameter-window/` in the updated working-review ZIP. It compares
the original two-dimensional map with the stated closed-form flow at
negative, zero and positive theta, including nonzero `g(0)` and even/odd
paths. It is not a proof, a check of the random initial law, or a uniform
error certificate. The ZIP now has 74 entries and SHA-256
`08e64063d7755bff7a1e9c18ca5f5bfa5bf03a961dfc2b84cf5b855dc7058b02`;
its manuscript and PDF were not changed. The standalone checker passed
eight source and twenty-two additional asset checksums, three LaTeX passes,
46 page raster comparisons, both figure CSVs and three figure renders on
this host. The new parameter-window script was separately rerun from a fresh
ZIP extraction and reproduced its CSV byte for byte on this host.

## Bounded-profile basin hypothesis: additional review evidence

The internal review bundle adds a source-specific counterexample and a reader
question concerning the boundedness assumption for the exact planar basin.
For the unbounded map-side admissible profile `g(x)=x²+x`, an open set has
scalar base coordinate tending to zero while its fibre diverges. This does
not contradict the manuscript, which retains boundedness, and the note makes
no claim of external novelty or positive limiting posterior mass. The
manuscript and PDF are unchanged. The 75-entry internal review ZIP SHA-256 is
`4a6b3bab23082b1ab64765a11439b7e367a84d3d1443073f3d9666217f25935d`.
The standalone checker passed the eight source and twenty-two asset hashes,
three LaTeX passes, 46 page render comparisons and all figure replays on this
host. Independent human mathematics review and author approval remain open.

## Lean fixed-test scope and current review version

The companion's `BoundedLipschitzConverges` quantifies a limit for each fixed
unit-bounded Lipschitz test; its definition does not itself put a supremum
across tests inside the limit. The working manuscript's Code Availability and
resource caption now state fixed-test posterior convergence explicitly; this
is a scope clarification and does not alter the independently argued
mathematical BL theorem. See `QT_LEAN_BL_TEST_SCOPE_20261124.md`.

Current main source SHA-256:
`2df40f3e5428de646e6433b1646357b52062a8697a5c5727fa160de6eabec7f2`.
Current 46-page working PDF SHA-256:
`a0489d0e205a0794d81843331258345f8267b7cc155a245782f92790e84f7efb`.
Current 76-entry internal review ZIP SHA-256:
`2ace968eabe0c65376696757546c8d0ac9496809f0aab2aa20075baffeee6f00`.
The standard checker passed eight source and twenty-two additional assets,
three LaTeX passes, 46 page render comparisons, two CSVs and three figure
renders on this host. Page 45 was also rendered and visually inspected at
100 dpi. The earlier full visual inspection applies to the previous PDF hash.
All author and independent-human-review gates remain open.

An alternative single ZIP with three corrected explanation files and six
historical logs was prepared without altering the original archive. Fresh
source extraction with the nine manifest-matched local dependency caches
passed `lake build` (8750 jobs) and the scoped checker (2369 declarations);
full evidence and exact hashes are in `QT_LEAN_REVISED_CANDIDATE_REPLAY_20261125.md`.
Neither candidate is approved for upload, and the historic generic checker
log's date attribution remains unresolved.
