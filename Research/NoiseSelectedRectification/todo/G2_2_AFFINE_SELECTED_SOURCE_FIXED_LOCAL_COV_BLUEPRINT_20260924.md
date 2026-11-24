# G2-2 affine selected-source fixed-local COV blueprint (2026-09-24)

Status: **passed at one specified centre and a specified positive radius cap.**

For `q : affineSheetPlaneStratum ()` and supplied `R > 0`, construct `r, c`
with `0 < r ≤ R` such that `Metric.ball q r` is a canonical owned local COV
cell and lies in the actual strict-IFT source chosen at `q`.

The actual-source theorem gives `rs > 0` with `ball q rs ⊆ chart(q).source`.
The canonical local theorem gives `rc, c > 0` and its full COV contract on
`ball q rc`.  Set `r = min R (min rs rc)` and restrict every contract field
to that smaller ball.

This is one fixed local cell.  It neither compares selected sources at two
centres nor changes `∀ q, ∃ r_q` into a uniform radius.  It supplies no grid,
nonescape, physical tube COV, coarea, tail, or posterior statement.

For a literal prescribed radius, rather than a cap, the minimum missing datum
is a certificate that that radius lies below the selected-source and every
canonical COV validity radius at the specified centre.  Uniformity still
requires selected-source transport or a uniform lower radius bound.
