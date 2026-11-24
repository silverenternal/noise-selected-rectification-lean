# N3 canonical-subcell fixed-cell caller audit (2026-09-26)

The strongest verified ratio endpoint is
`P2N3FixedCellRatioComposition20260926.tendsto_selected_physical_cell_ratio_of_normal_profile_and_remainder`.
It compiles and consumes the normal-coordinate DCT limits together with the
uniform prior-mass remainder envelope.  Its two geometry inputs are explicit:

* `hImage : A = physicalCell`;
* `hGap : univ \ A ⊆ promotedComplement`.

The canonical near-level subcell COV module proves measurability and an exact
ambient square-COV identity for each chart image/source subcell.  It does not
prove either input above for the disjointified physical cell.  In particular,
`univ \ A` contains the other allocated cells, so whole promoted-region gap
containment cannot be restricted to one cell without an additional separation
or off-fibre transport theorem.  The finite noninjective disjointification
countermodel in `N2DisjointificationImageObstruction20260926` confirms that
image equality cannot be inferred from source disjointification alone.

Therefore no unconditional canonical-subcell ratio theorem can be added from
current N2 atoms.  The exact remaining caller obligations are the cell image
identification and cell-level promoted-gap containment; the analytic ratio
middleware is complete and verified.
