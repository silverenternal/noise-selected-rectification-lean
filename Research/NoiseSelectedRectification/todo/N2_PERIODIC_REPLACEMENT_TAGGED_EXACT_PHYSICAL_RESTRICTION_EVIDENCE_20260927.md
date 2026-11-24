# Exact physical restriction decoded from the periodic replacement tag

`N2PeriodicReplacementTaggedExactPhysicalRestriction20260927.lean` proves, for every positive noise level, that the deterministic matched COV region is contained in the explicit physical region and the two regions agree almost everywhere under the genuine Gaussian posterior. Consequently their posterior restrictions are equal **as measures**. Composing this with the raw owner-tagged chart-image decoder proves that its decoded measure is exactly the posterior restricted to the explicit physical region.

This is a finite-noise statement for the deterministic replacement atlas. It neither identifies the replacement sources with the original least-grid canonical sources nor proves canonical `HasCanonicalNearLevelNonescape`. Focused compilation and printed-axiom inspection passed; the full registered build and trusted-boundary audit are recorded in `05_execution_ledger.md`.
