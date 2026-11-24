# N1 original canonical isolated-root union: uniform-ball necessity (2026-09-27)

`N1PeriodicCanonicalIsolatedUniformBallNecessity20260927.lean` proves that the genuine periodic residual has one smallness radius around **all** isolated roots, independent of the integer root label. The proof obtains a ball near root zero by continuity and transports it with the checked affine source translation and norm-preserving output reflection. It does not replace the rank-selected chart.

Consequently, `HasCanonicalNearLevelNonescape` for the literal `canonicalPhysicalRegion` forces one common root-centred ball inside that original canonical **union** at every isolated root. Combined with the existing sheet-strip necessity, the file gives a single radius simultaneously covering the entire sheet strip and all root balls. Conversely, arbitrarily small uncovered points around the isolated roots refute canonical nonescape.

This is a necessary union-level criterion. It neither identifies the chosen strict-IFT sources across roots nor proves that a uniform ball lies in each individual `Classical.choose` source. A union can cover a ball with several cells, so it also does not imply bounded least reciprocal-grid indices. The unconditional uniform chosen-source radius and canonical nonescape remain open.

Focused replay: `lake env lean Research/NoiseSelectedRectification/N1PeriodicCanonicalIsolatedUniformBallNecessity20260927.lean` exits 0 from the repository root. The four theorem axiom prints contain only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.
