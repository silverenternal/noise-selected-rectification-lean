# Finite-head rank suppression from actual selected images

`N2SelectedImageFiniteHeadRankSuppression20260926.lean` combines the per-cell curved-image Gaussian rank bound with the existing exact finite-head reassembly of the **literal promoted cells**. For any fixed finite head whose base ranks are at least `q`, it proves a constant `K` and a `K ε^q` bound for its true physical likelihood when `0 < ε ≤ 1`. If every base rank is strictly above `q`, the `ε^-q` rescaled physical likelihood tends to zero.

The proof atoms are: obtain each `K_n` from the selected-image COV/compact-image theorem; sum the actual disjoint-cell integrals; lower the power using `ε ≤ 1`; divide by the positive `ε^q`; and squeeze by `K ε`. The failure gate is an infinite head: cell-dependent `K_n` need not be summable, so this theorem cannot be used to exchange the fixed-head and countable-tail limits. It also gives no positive minimum-rank cell limit or posterior denominator floor.

This is an independent *direct-image proof route* to a finite-head conclusion already available through the larger canonical-source bound in `P2NSRSFiniteHeadRankSuppression.lean`, not an additional global asymptotic result.

Focused verification: `lake env lean Research/NoiseSelectedRectification/N2SelectedImageFiniteHeadRankSuppression20260926.lean` exited 0. Both printed theorem dependencies are `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`.
