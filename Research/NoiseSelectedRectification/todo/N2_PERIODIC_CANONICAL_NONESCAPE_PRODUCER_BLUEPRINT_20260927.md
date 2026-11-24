# Periodic canonical nonescape producer blueprint (2026-09-27)

Status: `in_progress` for the literal canonical source; F-side localization is a separate Lean atom.

## Target and predecessors

The exact target is `HasCanonicalNearLevelNonescape periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility periodicNSRSSkeleton_hasLocalStratumOwnership`. It asks for one `level > 0` such that every plane point with `‖periodicNSRSSkeleton.residual x‖ < level` lies in the union of **actual least reciprocal-grid** source balls. Predecessors are `P2NSRSCanonicalGridCOV.lean`, `P2NSRSCanonicalPhysicalRegion.lean`, `P2NSRSPositiveWitnessOwnership.lean`, and `P2NSRSPeriodicCleanCompatibility.lean`.

## Atomic proof skeleton

1. Prove directly from the literal F(s,y)=(y sin(πs), y(y−1)) that `‖F(s,y)‖ < 1/8` forces either `|y| < 1/4` or `|y−1| < 1/4`. This uses only the second residual coordinate and holds uniformly in s. Transport the claim to the actual Euclidean `periodicNSRSSkeleton.residual`, without silently identifying the product and Euclidean norms.
2. In the second band, the first residual coordinate and `y > 3/4` give `|sin(πs)| < 1/4` (the checked threshold); an elementary periodic sine localization would put s near some integer with one uniform horizontal width. This is a physical-envelope statement, independent of source choice.
3. Prove a **literal canonical source** inclusion for both branches: one fixed-width strip around the entire noncompact sheet, and a fixed-width neighborhood of every isolated root, must lie in `canonicalPhysicalRegion` built from least reciprocal-grid balls. A sufficient quantitative certificate is one grid index N valid at every sheet point and every isolated root. The exact source radius then has lower bound `1/(N+1)` by `reciprocalGridCanonicalOwnedCOVCellIndex_le_of_certificate`. A weaker sufficient condition is direct global coverage of these fixed physical bands by the actual source balls.
4. Compose (1)–(3) with a smaller residual threshold to obtain the target. The certificate must include the entire `IsCanonicalOwnedCOVCell` tuple, especially its strict-IFT source containment and determinant lower bound; an informal geometric disk alone does not bound the selected least index.

## Uniform radius and far-field failure gate

The sheet is noncompact. Pointwise source positivity and openness of its union yield uniform thickness only over compact tangent cores. For `s→∞`, radii can in principle shrink while every zero-fibre point remains covered. In addition, the isolated roots escape to infinity. The available periodic F formulas give periodicity of the forward map after an output sign and derivative conjugacy, but the strict local inverse and the complete canonical COV predicate have not been shown equivariant under integer translation. In particular, a `∀ root, ∃ radius(root)>0` theorem cannot be promoted to `∃ radius>0, ∀ root`. Check the actual reciprocal-grid predicate and least-index selector before any such promotion.

Failure/retirement gate: if a sequence of low-residual points escapes all literal selected source balls, the target is false. If a full uniform grid certificate or direct source coverage is proved and replayed, this blueprint can be retired in favor of the checked unconditional witness. A conditional source-inclusion theorem is not that witness.

## Focused result and exact remaining edge

`N2PeriodicCanonicalNonescapeProducer20260927.lean` now proves the first atom, strengthened to the phase condition. At threshold `1/8`, the actual Euclidean residual forces

```text
|y| < 1/4  OR  (|y−1| < 1/4 AND |sin(πs)| < 1/4).
```

It also proves that a **uniform complete reciprocal-grid certificate on every literal sheet point** bounds the actual least index and covers one ball of radius `1/(N+1)` at every sheet point. Finally, a conditional theorem composes physical localization with inclusion of those two physical bands in the actual canonical union. That inclusion is the explicit open antecedent; the conditional theorem is not an unconditional witness.

A repository search found no periodic theorem whose statement mentions `IsCanonicalOwnedCOVCell`, `IsReciprocalGridCanonicalOwnedCOVCell`, or the actual least-grid index before this file. `P2NSRSPeriodicSheetExplicitGridCOV.lean` uses an independent affine chart and its own grid certificate; it does not prove the complete canonical COV predicate. `P2NSRSPeriodicIsolatedLocalInverseTransport.lean` gives germ equality at each root, whereas the uniform-radius boundary audit records the missing common coordinate ball. Hence neither `s→s+2` nor integer-root translation is currently shown to preserve the full predicate or the least index. Formula-level periodicity of F alone is insufficient to make an arbitrary strict local-inverse neighborhood transport globally.

The literal far-field escape test remains: choose `s_k→∞` and `y_k→0` faster than `1/8`, or isolated roots `n_k→∞` with offsets tending to zero. These sequences have residual tending to zero; the checked localization theorem places them in its physical bands, but does not prove membership in the least-grid union. To prove nonescape, either establish actual source coverage of those bands or a weaker uniform near-zero source coverage with sufficient quantitative radius. To refute it, exhibit a sequence with residual tending to zero outside that literal union. No such sequence is established here.

Focused replay: `lake env lean Research/NoiseSelectedRectification/N2PeriodicCanonicalNonescapeProducer20260927.lean` exits 0. All six printed declarations have only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` appears.
