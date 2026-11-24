# Physical posterior conditioned on the matched replacement region

`N2PeriodicMatchedReplacementConditionalBL20260927.lean` defines the normalized restriction of the **genuine full-evidence periodic Gaussian posterior** to the deterministic matched replacement COV region. By the proved unmatched-region posterior decay, that region's true posterior mass tends to one; the normalized restriction is eventually a probability measure for positive noise. For every unit bounded-Lipschitz physical test it converges to the existing named ambient limit measure `periodicNSRSAmbientLimitMeasure`.

This is a physical measure on the original ambient `Plane`, using the deterministic replacement allocation and no original canonical `hnonescape` assumption. It is not the original least-grid canonical selected posterior, and it does not construct a chart-image pushforward identity. Focused Lean compilation passed; all three printed theorems use only `propext`, `Classical.choice`, and `Quot.sound`.
