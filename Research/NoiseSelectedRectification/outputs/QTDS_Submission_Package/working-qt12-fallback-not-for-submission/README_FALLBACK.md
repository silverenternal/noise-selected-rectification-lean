# QT12 fallback — internal review candidate, not for submission

This is a prepared alternative, not a decision to use the QT12 fallback and
not an author-approved submission. The current QTDS review draft and its
review ZIP remain separate and unchanged. The abstract visibly identifies this
PDF as an internal fallback. Authors, declarations and the Lean supplement
remain unconfirmed; independent human mathematical review remains outstanding.

This variant removes the parameter–noise-window theorem and its appendix,
abstract, introduction, conclusion and cover-letter claims. It retains the
unperturbed parabolic crossover, selected paths, supercritical and entrance
results, scalar-capture propositions, branch criterion and comparison, all
three figures, and explicit Martin–Tang–Chialvo and Leonel precedent
attribution. It makes no assertion that the omitted parameter-window theorem
is false. The historic parameter-window source and its audits remain in the
project's original review materials; do not include that source as a fallback
build input or confuse historical audits with the claims in this draft.

`SOURCE_SHA256.txt` records the seven manuscript build inputs. Requires
`pdflatex`, the journal class, `needspace`, and the usual TeX packages.
From this directory, verify and rebuild in a clean copy:

```sh
sha256sum -c SOURCE_SHA256.txt
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The named 44-page PDF was built from these inputs. PDF creation metadata may
make another successful output differ in bytes. The companion fallback review
ZIP uses the filename `review/QTDS_Working_Review_20261124.pdf` internally so
the repository's `manuscript/submission/check_review_bundle.py` can check it;
it has the same PDF bytes and contains the visible fallback notice. The ZIP's
`audit/` files describe their explicitly dated historical snapshots and do not
turn omitted material into assertions in this manuscript. Figure generators,
data, and the post-hoc numerical exploration are carried over for review.

This version cannot be submitted without an actual scope decision, updated
review/author/Lean sign-offs, confirmed declarations, the user-selected
supplement arrangement and a fresh final bundle and checks.

The Lean description is synchronized with the current main review wording: posterior convergence is asserted for each fixed bounded Lipschitz test, without claiming a formalized supremum BL metric. This alternative remains unselected and not for submission.
