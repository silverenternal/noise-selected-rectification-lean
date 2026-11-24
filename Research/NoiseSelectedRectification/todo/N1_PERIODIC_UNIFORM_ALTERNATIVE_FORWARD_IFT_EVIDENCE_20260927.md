# Uniform alternative strict-IFT certificates on the periodic root lattice

`N1PeriodicUniformAlternativeForwardIFT20260927.lean` starts with the actual periodic forward map's strict derivative at roots `0` and `1`. It chooses one fixed small ball for each parity orbit, then uses the proved exact two-shift error identity and `Int.even_or_odd` to obtain **one common positive radius** and `ApproximatesLinearOn` constant `1/4` at every integer isolated root.

The strengthened theorem chooses this radius so that every such physical ball also lies in the actual explicit nonlinear isolated COV chart source. Thus approximation and chart validity hold on the same uniform root ball.

On those same balls the module proves the quantitative inverse-Lipschitz inequality `‖x−y‖ ≤ 4‖periodicPlaneForward x−periodicPlaneForward y‖`, hence injectivity of the true forward map. These are uniform local inverse certificates for the alternative family.

This gives a constructive uniform family of admissible alternative sources for the true periodic model. It does not identify those sources with the original independently fixed `Classical.choose` strict-IFT sources and therefore does **not** prove original canonical `HasCanonicalNearLevelNonescape`. Focused Lean compilation and printed-axiom inspection passed; aggregate checks are recorded in `05_execution_ledger.md`.
