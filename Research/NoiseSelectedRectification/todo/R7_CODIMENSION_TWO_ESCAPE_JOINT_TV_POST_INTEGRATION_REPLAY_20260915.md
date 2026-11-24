# R7 codimension-two joint-TV post-integration replay (2026-09-15)

Status: **passed for source integration and reproducibility only.** This does
not establish priority, originality, a general noncompact-fibre theorem, Q2
classification, or submission readiness.

## Integrated theorem

The existing codimension-two extension now contains
Theorem thm:codimension-two-joint. It defines the branchwise
reciprocal-square cumulative coordinate U_epsilon on the cutoff interior,
clips its two tails to endpoint atoms, and sets W_epsilon=F_b/epsilon. For
the exact Borel-coefficient three-dimensional Gaussian family it proves

    d_TV(Law(U_epsilon,W_epsilon), Unif(0,1) tensor N_2(0,I_2))
      <= (4/c0^4+2)c1^2/T_L^2.

The proof includes the exact transformed density, the D/J deficit-tail
decomposition, endpoint singular mass J/I, the Borel cumulative
change-of-variables, and the alternating dyadic branch coefficient that
rules out a universal linear abs(X)/T_L law. The scope text limits joint TV
to this exact family.

## Replay

From manuscript/r2_beta_phase, the following completed twice on 2026-09-15:

    pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
    pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex

The second log has no undefined-reference, LaTeX-warning, overfull, or
underfull diagnostic. pdfinfo reports a 16-page A4 PDF, version 1.7.
pdffonts reports every listed font embedded.

SHA-256 at replay:

    8fc4bf823f24327bf1763e44602eb63b0f12b0eeab120225c80b23a43838e6eb  log_tail_main.tex
    5ea53b4d857d3ed237e11f5f9b1cb6510ab33451c76e7bd1116750906df6c8e3  log_tail_codimension_two_escape_extension.tex
    29b1d484de33f23784b6a7588e8dc0314e4b993d3d95828c43505f99c0e4be0d  log_tail_main.pdf

## Boundary

The integrated result is a joint total-variation theorem only for the
displayed exact Borel Gaussian family. It does not prove a general
codimension-two or noncompact-fibre theorem. The readable-comparator,
priority, Q2, and submission gates remain open; R7 remains
priority_unverified.
