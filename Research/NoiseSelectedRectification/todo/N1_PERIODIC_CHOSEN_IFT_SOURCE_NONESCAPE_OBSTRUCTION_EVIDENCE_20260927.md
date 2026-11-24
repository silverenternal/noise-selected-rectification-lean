# Necessary uniform balls in the actually chosen IFT root sources

`N1PeriodicChosenIFTSourceNonescapeObstruction20260927.lean` concerns the actual `Classical.choose` strict-IFT neighborhoods used by the existing least-grid construction. It proves original canonical `HasCanonicalNearLevelNonescape` forces a single positive-radius ball about every isolated root to lie in that root's chosen IFT source. Conversely, if holes in those chosen sources occur at every reciprocal scale, canonical nonescape is false.

The module does **not** prove that such holes exist for the fixed chosen neighborhoods. It makes the source-choice obstruction precise without presenting a logical shrinking-neighborhood model as a counterexample to the actual current choice. Focused Lean compilation and printed-axiom inspection passed; aggregate checks are recorded in `05_execution_ledger.md`.

It further proves that canonical nonescape forces a common finite ceiling on every isolated root's actual least-grid index. This discrete necessary condition is often easier to test than a metric-radius floor, but the theorem does not supply that ceiling.
